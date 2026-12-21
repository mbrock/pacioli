{
  description = "Agda development environment for pacioli";

  inputs.nixpkgs.url = "https://channels.nixos.org/nixos-unstable/nixexprs.tar.xz";

  outputs =
    { nixpkgs, ... }:
    let
      systems = [
        "x86_64-linux"
        "aarch64-linux"
        "x86_64-darwin"
        "aarch64-darwin"
      ];
      forAllSystems = nixpkgs.lib.genAttrs systems;
    in
    {
      devShells = forAllSystems (
        system:
        let
          pkgs = import nixpkgs { inherit system; };
          # nixpkgs lags behind Agda releases, so we use the official release
          # binaries. They need no patching: the Linux one is static and the
          # macOS ones link only against system libraries in /usr/lib. The
          # standard library is vendored under vendor/agda-stdlib (a checkout
          # of agda/agda-stdlib, currently v2.4.1) and registered via AGDA_DIR.
          agdaVersion = "2.9.0";
          agdaReleases = {
            x86_64-linux = {
              asset = "linux";
              hash = "sha256-qfmxnckRs2Ppf395OK5kLQLoFPcdLh7sVCiCXxrt54Y=";
            };
            aarch64-darwin = {
              asset = "macOS-arm64";
              hash = "sha256-eGX0bOnroTsmIEBaWbIxbOOOw7FKUKhgVG9FFzqC00M=";
            };
            x86_64-darwin = {
              asset = "macOS-x64";
              hash = "sha256-DJg6VF66voOpKE+juHqrfWy9IWi5uIwsoSq+VnU2seo=";
            };
          };
          agdaRelease =
            { asset, hash }:
            pkgs.stdenvNoCC.mkDerivation {
              pname = "agda-bin";
              version = agdaVersion;
              src = pkgs.fetchurl {
                url = "https://github.com/agda/agda/releases/download/v${agdaVersion}/Agda-v${agdaVersion}-${asset}.tar.xz";
                inherit hash;
              };
              sourceRoot = ".";
              dontConfigure = true;
              dontBuild = true;
              dontStrip = true;
              dontPatchShebangs = true;
              installPhase = "install -Dm755 agda $out/bin/agda";
            };
          # Agda publishes no aarch64-linux binary; fall back to nixpkgs there,
          # unwrapped because the wrapped pkgs.agda pins its own
          # --library-file and ignores AGDA_DIR.
          agda =
            if agdaReleases ? ${system} then
              agdaRelease agdaReleases.${system}
            else
              pkgs.agda.unwrapped or pkgs.haskellPackages.Agda;
        in
        {
          default = pkgs.mkShell {
            packages = [ agda ];

            shellHook = ''
              mkdir -p .agda
              export AGDA_DIR="$PWD/.agda"
              printf '%s\n%s\n' \
                "$PWD/pacioli.agda-lib" \
                "$PWD/vendor/agda-stdlib/standard-library.agda-lib" \
                > "$AGDA_DIR/libraries"
              printf '%s\n' pacioli > "$AGDA_DIR/defaults"
            '';
          };
        }
      );
    };
}

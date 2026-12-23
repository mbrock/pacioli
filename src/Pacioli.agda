{-# OPTIONS --safe #-}

-- This module formalises the construction behind double-entry
-- bookkeeping (DEB) as described in David Ellerman's "The Mathematics
-- of Double-Entry Bookkeeping" (Mathematics Magazine, 1985).
--
module Pacioli where

open import Pacioli.Core public
open import Pacioli.Completion public
open import Pacioli.Reduction public hiding (ℕ-∸-⊓)
open import Pacioli.Integers public
open import Pacioli.Vectors public using (module NonNegativeVectors)
open import Pacioli.Valuation public
open import Pacioli.Accounting public
open import Pacioli.Ledger public
open import Pacioli.Reporting public
open import Pacioli.Financial public
open import Pacioli.Adequacy public
open import Pacioli.Distinctions public
open import Pacioli.Transfers public
open import Pacioli.Reconciliation public
open import Pacioli.Companion public
open import Pacioli.Forest public
open import Pacioli.Incidence public
open import Pacioli.Geometry public
open import Pacioli.Turnover public
open import Pacioli.Redundancy public
open import Pacioli.Controls public
open import Pacioli.Solvency public
open import Pacioli.RingBuffer public
open import Pacioli.Permission public
open import Pacioli.Closing public
open import Pacioli.Custody public
open import Pacioli.Period public
open import Pacioli.Homotopy public
open import Pacioli.Homology public
open import Pacioli.Settlement public
open import Pacioli.Signal public
open import Pacioli.LinearBuffer public
open import Pacioli.BufferTime public
open import Pacioli.WriteLoop public
open import Pacioli.Odometer public
open import Pacioli.Handoff public
open import Pacioli.Retry public
open import Pacioli.Knowledge public
open import Pacioli.History public
open import Pacioli.Examples public

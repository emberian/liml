{-# OPTIONS --cubical --safe --guardedness #-}
module GenerativeBranchSyntax where

open import Cubical.Foundations.Prelude

-- One grammar for authored, arity-normal and unscoped wire syntax. The
-- head controls the type of its reply slot. A selected paid result binds
-- the returned name and ticket for the particular next block, if any.
module Syntax (Index : Type) (Head : Index → Type)
  (Subject : (s : Index) → Head s → Type) (advance : Index → Index) (Addr : Type) where
  mutual
    data Block (s : Index) : Type where
      demand : (h : Head s) → Ways s h → Block s

    data Ways (s : Index) (h : Head s) : Type where
      finish : Subject s h → Ways s h
      follow : Subject s h → Block (advance s) → Ways s h
      inspect : Addr → Subject s h → Ways s h → Ways s h → Ways s h

{-# OPTIONS --cubical --safe --guardedness #-}
module Resident where

import ResidentLanguage
import ProtocolInitiality
import ResidentReconstruction
import SourceInitiality
import SourceEquations
import GroundEmbedding
import GrowthResident
import FiberGrowth
import ExchangeCube

-- Author a typed source image, assemble its repairs, and interpret its runs.
module Language = ResidentLanguage.Machine
module Reconstruction = ResidentReconstruction.Rebuild
module ViewChange = ProtocolInitiality.ViewChange
module Interpretations = SourceInitiality.For
module Equations = SourceEquations.Laws

-- Interpretations at particular signatures.
module Ground = GroundEmbedding.Ground
module GrowingFiber = GrowthResident.Growth
module Descent = FiberGrowth.Growth
module Exchange = ExchangeCube.MachineCube

import LiveInteraction
module Interaction = LiveInteraction

import PersistentImage
import PresentedImage
import ResidentUniverse
import LayerMaps
import PureAlgebra
import LanguageInitiality
import TypedHandoff
import ModalCubes
import ResidentModel

module Persistent = PersistentImage.Persistent
module Presentation = PresentedImage.At
module RawAlgebra = LanguageInitiality.Fixed
module Universe = ResidentUniverse.Hierarchy

-- Equations, their executable fragments and the syntax visible to a resident.
import NormalizedResident
import ImageNormalization
import CriticalClock
import NormalizationOmniscience
import ScheduleDescent
import RequestNormalization
import ConversionWitnessHistory
import CanonicalRequest
import GrowingRequest
import TicketCompilation
import KeyReadback
import PureLambda
import PureCriticalPairs
import PureSourceTermination
import PureNormalRepresentatives
import PureSiteWord
import PureRuleCertificates
import NamedPureRoutes
import PureSubstitutionCompletion
import PresentedPureConversion
import ReflectedCalculus
import ReflectedClock
import ReflectedProgram
import ReflectedIdentity
import InternalClock
import ResidentInspector
import QuotedSubstitution

module NormalBodies = NormalizedResident.Source
module NormalRequests = NormalizedResident.Requests
module InternalLanguage = ReflectedCalculus.Syntax

-- A resident may repair a changed reply type, fork its archive, or narrow
-- the visible runs. These modules expose the obligations on each operation.
import ForkMergeOrder
import ForkMergeClock
import ResidentGrowthRepair
import GrowingExecutions
import VisibilityGrowth
import VisibleTotalSpace
import FiniteDonorFamily
import ReflectedFreeTheorems
import ReflectedParametricGrowth
import RelationalSequence
import ReflectedForkTransport
import VisibilityHolonomy
import GeneratedDonorExample
import ReflectedGrowthObservations
import ReflectedWindingClassification
import ResidentGrowthDonors
import ReflectedTicketReadback
import ReceiptQuantifiers
import ReflectedWindingRealization
import Transfer
import ConversionFrame
import ConversionFrameClock
import ConversionFrameEditor
import ConversionFrameFlight
import ConversionFrameFlightAdmission
import ConversionFrameGrowth
import ConversionFrameGrowthSource
import ConversionFrameRequest
import ConversionSyntax
import ConversionSyntaxBound
import ConversionSyntaxBoundQuote
import ConversionSyntaxBoundTable
import ConversionSyntaxClock
import ConversionSyntaxClockFrame
import ConversionSyntaxCompiler
import ConversionSyntaxEditing
import ConversionSyntaxEditingMerge
import ConversionSyntaxEditingPacket
import ConversionSyntaxEditingPrograms
import ConversionSyntaxEditingRules
import ConversionSyntaxEditingSubstitution
import ConversionSyntaxEditingSynthesis
import ConversionSyntaxFocused
import ConversionSyntaxObservation
import ConversionSyntaxObservationClock
import ConversionSyntaxObservationEdit
import ConversionSyntaxObservationLanguage
import ConversionSyntaxObservationLimit
import ConversionSyntaxOperands
import ConversionSyntaxReflected
import ConversionSyntaxRegisters
import ConversionSyntaxRelation
import ConversionSyntaxWords
import ConversionSyntaxWordsExecution
import ConversionSyntaxWordsOpcode

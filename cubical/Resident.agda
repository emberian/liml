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
-- Whole-image transformations and their receipt semantics.
import EffectGrafting
import EffectTransformerLogic
import EffectTransformersLossless
import EffectGenericReplay
import EffectGenericClockRun

-- Online implementations and the authority to intervene before return.
import HandlerRepresentation
import AuthoredHandler
import HandlerViewChange
import HandlerStaging
import HandlerObservation
import EditedFrontier
import EffectHandlerStrategy
import EffectTransformerSeparation

-- How much future a source program or a change of clock can expose.
import EffectFiniteCut
import EffectFiniteIterationExample
import EffectFiniteIterationRelation
import ProductiveClockHandler
import ProductiveCofinality

-- Portable words, covering the loaded machine and its reachable editor cuts.
import OpenImagePacket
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

-- Dependent telescopes over the simply typed terms of PureLambdaSyntax, with
-- a decision procedure for typing normal forms.
import GenerativeTelescope
import GenerativeNormalCheck

-- Evidence needed when a finite family of cases or a cell signature grows.
import InternalOperationFiniteFamily
import CellularSignatureGrowth

-- Loaded at run time. calculus/generative_source.py, generative_compact.py and
-- guarded_query.py write a module of constructor applications that imports
-- these, run the type checker on it, and read back a normal form.
import GenerativeCompactHistory
import GenerativeGroundSelectors
import GenerativeGuardedGroundQuery
import GenerativeGuardedQueryService
import GenerativeKeyTrace
import GenerativeKeyTraceGrid
import GenerativeNativeClosureImage
import GenerativeNativeClosureTrace
import GenerativeNativeImage
import GenerativeNativeSliceCapture
import GenerativeNativeSliceImage
import GenerativeWire
import GenerativeWireImage
import GenerativeWirePacket

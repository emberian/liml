{-# OPTIONS --cubical --safe --guardedness #-}
module GenerativeResident where

-- Author a program in a telescope, normalize its dependent judgment,
-- and compare families whose reply indices are written key programs.
import GenerativeTelescope
import GenerativeTelescopeConversion
import GenerativeTelescopeReadback
import GenerativeNormalSubstitution
module Syntax = GenerativeTelescope
module FamilyConversion = GenerativeTelescopeConversion
module Readback = GenerativeTelescopeReadback
module Environments = GenerativeNormalSubstitution

-- Quote authored terms with the annotations needed to reconstruct the
-- original derivation's judgment, including redexes in the source.
import GenerativeAnnotationQuotation
import GenerativeAnnotatedScope
import GenerativeAnnotatedRequest
module Quotation = GenerativeAnnotationQuotation
module Programs = GenerativeAnnotatedScope
module AnnotatedRequests = GenerativeAnnotatedRequest

-- Receive a normal request at a locally given telescope, move the
-- archive with a checked substitution and deliver an actual reply.
import GenerativeRequestSource
import GenerativeRequestReceiver
import GenerativeRequestSubstitution
import GenerativeRequestDelivery
module Requests = GenerativeRequestSource
module Receiver = GenerativeRequestReceiver
module Relocation = GenerativeRequestSubstitution
module Delivery = GenerativeRequestDelivery

-- For proof-valued meanings, choose the key and ticket spaces and the
-- answer family in GenerativeEmbedding.Model. GenerativeCutRealization
-- classifies its paid cuts and GenerativeRequestMeaning interprets replies.

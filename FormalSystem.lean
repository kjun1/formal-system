-- Full-library entry point, including all checked examples.
-- Imports are grouped by responsibility; each module declares its own dependencies.

-- Foundation
import FormalSystem.Foundation.Gluing
import FormalSystem.Foundation.PartialMatch
import FormalSystem.Foundation.Relations

-- Core
import FormalSystem.Core.Binding
import FormalSystem.Core.Category
import FormalSystem.Core.Edits
import FormalSystem.Core.Laws
import FormalSystem.Core.Model
import FormalSystem.Core.Order
import FormalSystem.Core.PartGraph
import FormalSystem.Core.Structure

-- Structure
import FormalSystem.Structure.Graph
import FormalSystem.Structure.Overlap
import FormalSystem.Structure.Pushout
import FormalSystem.Structure.Retention
import FormalSystem.Structure.Rooted

-- Behavior
import FormalSystem.Behavior.Abstraction
import FormalSystem.Behavior.Category
import FormalSystem.Behavior.Composition
import FormalSystem.Behavior.LTS
import FormalSystem.Behavior.Liveness
import FormalSystem.Behavior.Observation
import FormalSystem.Behavior.Pushout
import FormalSystem.Behavior.Recovery
import FormalSystem.Behavior.Shared
import FormalSystem.Behavior.Simulation
import FormalSystem.Behavior.Transaction

-- Semantics
import FormalSystem.Semantics.Behavior
import FormalSystem.Semantics.Composition
import FormalSystem.Semantics.Contract
import FormalSystem.Semantics.Institution
import FormalSystem.Semantics.Specification
import FormalSystem.Semantics.Transport

-- Representation
import FormalSystem.Representation.Codec
import FormalSystem.Representation.Replay

-- Design
import FormalSystem.Design.Allocation
import FormalSystem.Design.Intent

-- Control
import FormalSystem.Control.Decision
import FormalSystem.Control.Feedback
import FormalSystem.Control.Hierarchy

-- System
import FormalSystem.System.Certified
import FormalSystem.System.CertifiedObservation
import FormalSystem.System.Dynamic.Async
import FormalSystem.System.Dynamic.Binding
import FormalSystem.System.Dynamic.Certified
import FormalSystem.System.Dynamic.Model
import FormalSystem.System.Dynamic.Observation
import FormalSystem.System.Dynamic.Restriction
import FormalSystem.System.Management
import FormalSystem.System.Observed
import FormalSystem.System.ObservedBinding
import FormalSystem.System.Shared
import FormalSystem.System.SharedObservation

-- History
import FormalSystem.History.Bound
import FormalSystem.History.Cutover
import FormalSystem.History.Event
import FormalSystem.History.Replay
import FormalSystem.History.Retained
import FormalSystem.History.Timed
import FormalSystem.History.Tracked
import FormalSystem.History.Versioning

-- Verification
import FormalSystem.Verification.Assessment
import FormalSystem.Verification.Dependency
import FormalSystem.Verification.Evidence
import FormalSystem.Verification.Validation

-- Profiles
import FormalSystem.Profiles.Operation
import FormalSystem.Profiles.Resources
import FormalSystem.Profiles.Workflow
import FormalSystem.Profiles.WorkflowBinding

-- Examples and integration witnesses
import FormalSystem.Examples.Foundation.PartialMatch

import FormalSystem.Examples.Core.Basic
import FormalSystem.Examples.Core.Category
import FormalSystem.Examples.Core.Laws

import FormalSystem.Examples.Structure.Pushout

import FormalSystem.Examples.Behavior.Abstraction
import FormalSystem.Examples.Behavior.Category
import FormalSystem.Examples.Behavior.Composition
import FormalSystem.Examples.Behavior.LTS
import FormalSystem.Examples.Behavior.Liveness
import FormalSystem.Examples.Behavior.Pushout
import FormalSystem.Examples.Behavior.Recovery
import FormalSystem.Examples.Behavior.Shared

import FormalSystem.Examples.Semantics.Composition
import FormalSystem.Examples.Semantics.Contracts
import FormalSystem.Examples.Semantics.Institution

import FormalSystem.Examples.Representation.Codec

import FormalSystem.Examples.Design.Allocation

import FormalSystem.Examples.Control.Feedback
import FormalSystem.Examples.Control.Hierarchy

import FormalSystem.Examples.System.Certified
import FormalSystem.Examples.System.Dynamic.Async
import FormalSystem.Examples.System.Dynamic.Certified
import FormalSystem.Examples.System.Dynamic.Model
import FormalSystem.Examples.System.Dynamic.Observation
import FormalSystem.Examples.System.Management
import FormalSystem.Examples.System.Observed
import FormalSystem.Examples.System.Shared
import FormalSystem.Examples.System.SharedObservation

import FormalSystem.Examples.History.Binding
import FormalSystem.Examples.History.Bound
import FormalSystem.Examples.History.Cutover
import FormalSystem.Examples.History.Timed
import FormalSystem.Examples.History.Tracked
import FormalSystem.Examples.History.Versioning

import FormalSystem.Examples.Verification.Assessment
import FormalSystem.Examples.Verification.Dependency
import FormalSystem.Examples.Verification.Evidence
import FormalSystem.Examples.Verification.Validation

import FormalSystem.Examples.Profiles.Operation
import FormalSystem.Examples.Profiles.Resources
import FormalSystem.Examples.Profiles.Workflow

import FormalSystem.Examples.Integration.Storage
import FormalSystem.Examples.Integration.StorageEvidence

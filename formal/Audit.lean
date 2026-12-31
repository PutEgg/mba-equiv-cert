import Shared
import Product
import Local
import Signedness
import Exact
import Residual
import Rotation
import PathBounds
import ShiftBounds
import Observation
import Word
import Diagram
import Barrel
import Rounding
import Columns
import Finite
import Difference
import Window
import Range
import Shift
import Example
import Span
import Minimum
import Split
import Suffix
import Parity
import Lowering
#print axioms MBA.Machine.checkSound
#print axioms MBA.Machine.zero_iff
#print axioms MBA.Machine.edge_iff
#print axioms MBA.Machine.uniqueAt
#print axioms MBA.Demo.certified
#print axioms MBA.Lowering.correct
#print axioms MBA.Lowering.compile
#print axioms MBA.LinearSteps.zero_iff
#print axioms MBA.LinearSteps.mapSpan
#print axioms MBA.Evaluation.minimum
#print axioms MBA.Evaluation.forced
#print axioms MBA.Evaluation.hitBounds
#print axioms MBA.Evaluation.sharedLower
#print axioms MBA.Shared.separateLeft
#print axioms MBA.Shared.separateRight
#print axioms MBA.Shared.shared
#print axioms MBA.Shared.joint
#print axioms MBA.Shared.gaps
#print axioms MBA.Split.enough
#print axioms MBA.Split.separates
#print axioms MBA.Split.optimal
#print axioms MBA.LinearSteps.suffixSpan
#print axioms MBA.LinearSteps.Projection.liftSpan
#print axioms MBA.LinearSteps.sufficient
#print axioms MBA.LinearSteps.optimal
#print axioms MBA.Parity.identity
#print axioms MBA.Shift.padding
#print axioms MBA.Shift.noncausal
#print axioms MBA.Shift.window
#print axioms MBA.Shift.highPart
#print axioms MBA.Shift.recover
#print axioms MBA.Shift.complete
#print axioms MBA.Range.product
#print axioms MBA.Range.signBytes
#print axioms MBA.Range.highHalves
#print axioms MBA.Window.quotient
#print axioms MBA.Window.extract
#print axioms MBA.Window.reuse
#print axioms MBA.Window.withCarry
#print axioms MBA.Window.carryBound
#print axioms MBA.Window.projection
#print axioms MBA.Window.projectSame
#print axioms MBA.Range.signedProduct
#print axioms MBA.Range.productDifference
#print axioms MBA.Columns.View.equal
#print axioms MBA.Columns.U.uadd
#print axioms MBA.Columns.U.sadd
#print axioms MBA.Columns.U.umul
#print axioms MBA.Columns.U.smul
#print axioms MBA.Columns.U.lowAdd
#print axioms MBA.Columns.highSub
#print axioms MBA.Columns.lowSub
#print axioms MBA.Finite.block
#print axioms MBA.Finite.join
#print axioms MBA.Barrel.exactStages
#print axioms MBA.Barrel.runtime
#print axioms MBA.Barrel.trim
#print axioms MBA.Barrel.domain
#print axioms MBA.Barrel.selected
#print axioms MBA.Barrel.masked
#print axioms MBA.Barrel.halfEq
#print axioms MBA.Barrel.residuals
#print axioms MBA.Range.halfProduct
#print axioms MBA.Range.roundedHalfProduct
#print axioms MBA.Diagram.step
#print axioms MBA.Diagram.guarded
#print axioms MBA.Word.signMask
#print axioms MBA.Word.complement
#print axioms MBA.Word.addChoice
#print axioms MBA.Word.sameZero
#print axioms MBA.Word.signedness
#print axioms MBA.Observation.lift
#print axioms MBA.Observation.product
#print axioms MBA.Observation.unitAdjust
#print axioms MBA.Word.lowAgreement
#print axioms MBA.Word.negativePower
#print axioms MBA.Word.lowProduct
#print axioms MBA.Observation.fiber
#print axioms MBA.Observation.powerAdjust
#print axioms MBA.ShiftBounds.count
#print axioms MBA.ShiftBounds.low
#print axioms MBA.ShiftBounds.odd
#print axioms MBA.ShiftBounds.positive
#print axioms MBA.ShiftBounds.ones
#print axioms MBA.ShiftBounds.choose
#print axioms MBA.ShiftBounds.bor
#print axioms MBA.ShiftBounds.includes
#print axioms MBA.ShiftBounds.aligned
#print axioms MBA.ShiftBounds.least
#print axioms MBA.ShiftBounds.alignLeft
#print axioms MBA.ShiftBounds.alignCrop
#print axioms MBA.ShiftBounds.alignMask
#print axioms MBA.ShiftBounds.maxNonneg
#print axioms MBA.ShiftBounds.addNonneg
#print axioms MBA.ShiftBounds.backSign
#print axioms MBA.ShiftBounds.cropLow
#print axioms MBA.ShiftBounds.subBound
#print axioms MBA.ShiftBounds.noWrap
#print axioms MBA.ShiftBounds.signCorrection
#print axioms MBA.ShiftBounds.opposite
#print axioms MBA.ShiftBounds.smallIndex
#print axioms MBA.ShiftBounds.caseSmall
#print axioms MBA.ShiftBounds.legalSum
#print axioms MBA.ShiftBounds.clipped
#print axioms MBA.Paths.signedUpper
#print axioms MBA.Paths.signedLower
#print axioms MBA.Paths.signTest
#print axioms MBA.Paths.signedPositive
#print axioms MBA.Paths.smallSign
#print axioms MBA.Paths.reuseGuard
#print axioms MBA.Paths.dropGuard
#print axioms MBA.Paths.splitSign
#print axioms MBA.Paths.maskAbove
#print axioms MBA.Paths.rejoin
#print axioms MBA.Paths.complementLeft
#print axioms MBA.Paths.lowProduct64
#print axioms MBA.Paths.andLeft
#print axioms MBA.Paths.andRight
#print axioms MBA.Paths.idem
#print axioms MBA.Paths.invertTwice
#print axioms MBA.Paths.predicate
#print axioms MBA.Paths.one
#print axioms MBA.Paths.beqSwap
#print axioms MBA.Paths.msbFree
#print axioms MBA.Paths.bitTest
#print axioms MBA.Paths.flagBit
#print axioms MBA.Paths.upperHalf
#print axioms MBA.Paths.carryOK
#print axioms MBA.Paths.selectScaled
#print axioms MBA.Paths.scale
#print axioms MBA.Paths.pick
#print axioms MBA.Paths.onSmall
#print axioms MBA.Paths.shiftOne
#print axioms MBA.Paths.shiftOneSigned
#print axioms MBA.Paths.validFlag
#print axioms MBA.Paths.octet
#print axioms MBA.Paths.octetShift
#print axioms MBA.Paths.signedAddGuard
#print axioms MBA.Paths.extendBound
#print axioms MBA.Paths.leftBound
#print axioms MBA.Paths.maskLeft
#print axioms MBA.Paths.maskRight
#print axioms MBA.Rotation.pairRight
#print axioms MBA.Rotation.pairLeft
#print axioms MBA.Rotation.funnelRight
#print axioms MBA.Rotation.funnelLeft
#print axioms MBA.Rotation.bitRight
#print axioms MBA.Rotation.orbit
#print axioms MBA.Rotation.offDomain
#print axioms MBA.Rotation.classes
#print axioms MBA.Rotation.chosen
#print axioms MBA.Rotation.low32
#print axioms MBA.Rotation.low64
#print axioms MBA.Rotation.back32
#print axioms MBA.Rotation.back64
#print axioms MBA.Signedness.diffBit
#print axioms MBA.Signedness.afterLeft
#print axioms MBA.Signedness.field
#print axioms MBA.Cuts.realize
#print axioms MBA.Cuts.transfer
#print axioms MBA.Cuts.shortCount
#print axioms MBA.Cuts.cofactor
#print axioms MBA.Product.exactWidth
#print axioms MBA.Product.bound
#print axioms MBA.Product.unsigned
#print axioms MBA.Product.nonnegative
#print axioms MBA.Product.signed
#print axioms MBA.Product.upperSign
#print axioms MBA.Product.twice
#print axioms MBA.Product.recover
#print axioms MBA.Product.swapByte
#print axioms MBA.Product.funnelByte
#print axioms MBA.Product.upperDifference
#print axioms MBA.Signedness.masked
#print axioms MBA.Signedness.maskedLow
#print axioms MBA.Signedness.keepLSB
#print axioms MBA.Signedness.zeroPad

#print axioms MBA.Residual.delta
#print axioms MBA.Residual.cover
#print axioms MBA.Residual.Guard.admitted
#print axioms MBA.Residual.Guard.maps
#print axioms MBA.Residual.Guard.fixes
#print axioms MBA.Residual.Guard.sameRows
#print axioms MBA.Exact.recoverBit
#print axioms MBA.Exact.recoverMask
#print axioms MBA.Exact.recoverSigned
#print axioms MBA.Exact.exactIff
#print axioms MBA.Exact.combined
#print axioms MBA.Exact.union

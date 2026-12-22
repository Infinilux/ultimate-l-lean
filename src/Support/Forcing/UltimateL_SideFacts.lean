import UltimateL_SideClosed
import UltimateL_CaptureDirected
import UltimateL_PrelimNamed

/-!
# The side-forcing facts used in the height computation

Soundness of the carrier suffices; no converse from external to
internal elementarity is needed. Closure is supplied either by the
external presentation or by the internally coded directed-union lemma.
-/
namespace UltimateL.CoveringInternal
open YesMetaZFC.SetTheory
open YesMetaZFC.SetTheory.InnerModel
open YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.Forcing.Internal
open UltimateL.Prelim UltimateL.CaptureModel

universe u
variable {M : Structure.{u}} (C : M.Models ZFC)
local notation "Z" => ZFC.models_zf_l C
local notation "I" => kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))

structure SideFacts (a : Parameters M) (P R : M.Domain) : Prop where
  sound : ∀ X, M.mem X P → a.HighCond I X
  order : ∀ H X, Entry_d M H X R ↔
    M.mem H P ∧ M.mem X P ∧ EndExt M a.delta (V_d I) H X
  forcing : Cond_order_d M P R P
  closed : a.Data I → Closed_d I P R P a.omega
  bound : a.Data I → ∀ D, Small I a.kind a.omega a.delta D → (∃ x, M.mem x D) →
    Sub M D P → DirectedOn M a.delta (V_d I) D →
      ∃ L, M.mem L P ∧ ∀ x, M.mem x D → Entry_d M L x R

variable {a : Parameters M} {W P R : M.Domain}

theorem Side.facts (side : Side a I P R) : SideFacts C a P R := by
  refine ⟨fun X => (side.carrier X).mp,side.order,side.cond_order C,fun d => side.closed C d,?_⟩
  intro d D small ne sub dir
  obtain ⟨L,hl,lb⟩ := directed_closed_carrier C d.towerData.omega d.above d.regular
    side.carrier small ne sub dir
  exact ⟨L,hl,fun x hx => (side.order L x).mpr ⟨hl,sub x hx,lb x hx⟩⟩

theorem upper_facts (up : a.Upper I W P R) : SideFacts C a P R := by
  refine ⟨fun _ => up.sound Z,up.graph,up.order,
    fun d => side_closed C up.isOmega d.above d.regular up.toSidePoset,?_⟩
  intro d D small _ sub dir
  apply side_directed_2_7 C up.isOmega d.above d.regular up.toSidePoset small sub
  intro X Y hx hy
  obtain ⟨L,hl,lx,ly⟩ := dir X hx Y hy
  exact ⟨L,hl,(up.graph L X).mpr ⟨sub _ hl,sub _ hx,lx⟩,
    (up.graph L Y).mpr ⟨sub _ hl,sub _ hy,ly⟩⟩

end UltimateL.CoveringInternal

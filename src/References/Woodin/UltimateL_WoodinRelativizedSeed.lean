import UltimateL_CaptureImage
import YesMetaZFC.Model.SetTheory.Relations.CollectCode
import YesMetaZFC.Model.SetTheory.Internal.Hereditary

/-! # Restrict an elementary map to the actual source and target cuts

Relativize every formula by its actual membership graph. The source
rank need not be elementary in the whole source, and the target rank
need not be elementary in the whole target. The comparison is between
the two ranks, not between a rank and a whole model. -/

namespace UltimateL.Intro.WeakCollapse
open YesMetaZFC.SetTheory
open Definitional.Project InnerModel Internal
open UltimateL.CaptureModel

universe u v
variable {M : Structure.{u}} {N : Structure.{v}}
local_alias "I" => kp_pair_l (ZF.modelsKP ZM)
local_alias "J" => kp_pair_l (ZF.modelsKP ZN)

variable {𝒞 : OrderedPairConvention} (i : 𝒞.Interpretation M) in
private set_predicate CutMembershipGraph_d / cutMembershipGraph_m (X R) in M using i :=
  ⟪∀ x y, Formula.satisfies_orderedPairMem_iff(x,y,R) ↔ x ∈ X ∧ y ∈ X ∧ x ∈ y⟫

/-- Real relativized elementarity of j↾T into the actual j(T)-cut. -/
theorem elementary_actual_rank_restriction (ZM : M.Models ZF) (ZN : N.Models ZF) {j : M.Domain → N.Domain}
    (el : Elementary M N j) {T : M.Domain}
    (nt : Nonempty {x // M.mem x T}) (nj : Nonempty {y // N.mem y (j T)}) :
    Elementary (rt_model_l T nt) (rt_model_l (j T) nj)
      (fun x => ⟨j x.val,(Elementary.mem el x.val T).mpr x.property⟩) := by
  let x₀ := Classical.choice nt
  let y₀ := Classical.choice nj
  obtain ⟨c,R,source,read⟩ := smdl_membership_l I ZM (show ∃ x, M.mem x T from ⟨x₀.val,x₀.property⟩)
  let D := rt_model_l T nt
  let E := rt_model_l (j T) nj
  let D' := smdl_structure_l I (R := R) source.2.1
  let E' := smdl_structure_l J (R := j R) (show ∃ y, N.mem y (j T) from ⟨y₀.val,y₀.property⟩)
  let l : D.Domain → D'.Domain := fun x => ⟨x.val,x.property⟩
  let r : E.Domain → E'.Domain := fun y => ⟨y.val,y.property⟩
  let ξ : Env M 2 := ⟨Fin.cases T (fun _ => R),fun _ => T⟩
  let ζ := image_env_l j ξ
  have targetRead : CutMembershipGraph_d J (j T) (j R) :=
    (cutMembershipGraph_sat_l J ζ (.bound 0) (.bound 1)).mp
      ((el _ (cutMembershipGraph_m_freeClosed _ _ rfl rfl) ξ ζ (fun _ => rfl)).mpr
        ((cutMembershipGraph_sat_l I ξ (.bound 0) (.bound 1)).mpr read))
  have lmem a b : D.mem a b ↔ D'.mem (l a) (l b) :=
    ⟨fun h => (read _ _).mpr ⟨a.property,b.property,h⟩,
      fun h => ((read _ _).mp h).2.2⟩
  have rmem a b : E.mem a b ↔ E'.mem (r a) (r b) :=
    ⟨fun h => (targetRead _ _).mpr ⟨a.property,b.property,h⟩,
      fun h => ((targetRead _ _).mp h).2.2⟩
  intro n φ closed ρ τ move
  have L := formula_image_l l (fun a => ⟨⟨a.val,a.property⟩,rfl⟩) lmem φ ρ
  have R' := formula_image_l r (fun a => ⟨⟨a.val,a.property⟩,rfl⟩) rmem φ τ
  let env : Env M (n+2) := ⟨Fin.cases T (Fin.cases R (fun i => (ρ.bound i).val)),fun _ => T⟩
  let out := image_env_l j env
  let terms : Fin n → Term (n+2) := fun i => .bound i.succ.succ
  let body := rr_rel_m kpair_convention_l φ (.bound 0) (.bound 1) terms
  have fc : body.FreeClosed := rr_rel_closed_l _ φ closed _ _ _ rfl rfl (fun _ => rfl)
  have inL := rr_rel_sat_l I source.2.1 φ closed (image_env_l l ρ) env (.bound 0) (.bound 1) terms
    rfl rfl (fun _ => rfl)
  have inR := rr_rel_sat_l J (show ∃ y, N.mem y (j T) from ⟨y₀.val,y₀.property⟩) φ closed
    (image_env_l r τ) out (.bound 0) (.bound 1) terms rfl rfl
    (fun i => (congrArg Subtype.val (move i)).symm)
  exact R'.trans (inR.symm.trans ((el body fc env out (fun _ => rfl)).trans (inL.trans L.symm)))

#print axioms elementary_actual_rank_restriction

end UltimateL.Intro.WeakCollapse

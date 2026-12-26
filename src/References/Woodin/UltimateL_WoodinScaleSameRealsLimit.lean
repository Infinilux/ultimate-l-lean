import UltimateL_WoodinNormVectorScaleTree
import UltimateL_WoodinSameRealsSequences

/-! # Transferring the scale membership law without a lower ordinal vector
An ambient branch supplies an ordinal vector that need not itself be
in the lower model. Recover the actual sequence of approximating reals
from one real code, then pull each eventual coordinate value separately
from the checked ordinal alphabet. The lower law only quantifies over
a real and a sequence of reals, not over the upper branch vector. -/
namespace UltimateL.Intro.WeakCollapse
open YesMetaZFC.SetTheory
open Definitional.Project InnerModel Internal Descriptive LargeCardinal Pmax Relative Stationary
open YesMetaZFC.Model.Forcing.Internal UltimateL.Sealing
universe u v
variable {M : Structure.{u}} {E : Structure.{v}} (W : M.Models ZF) (ZE : E.Models ZF)
variable (e : FullMap M E)
local_alias "I" => kp_pair_l (ZF.modelsKP W)
local_alias "J" => kp_pair_l (ZF.modelsKP ZE)

/-- The usual membership conclusion of a scale limit, formulated using
eventual constancy separately for each norm. The limit ordinal sequence
is not a parameter and need not belong to this model. -/
def ScaleCoordinateLimit (w κ U C : M.Domain) : Prop :=
  ∀ x a : M.Domain, Fn0_d w w x → Fn0_d w U a →
    (∀ i, M.mem i w → ∃ z b m, Rd_entry_d i z x ∧ M.mem b κ ∧ M.mem m w ∧
      ∀ n, M.mem n w → M.MemberSubset m n → ∀ y, Rd_entry_d n y a →
        ∃ g, Rd_entry_d y g C ∧ Rd_entry_d i z y ∧ Rd_entry_d i b g) →
    M.mem x U

include W ZE in
private theorem scale_coordinate_entry (i z f : M.Domain) :
    Rd_entry_d i z f ↔ Rd_entry_d (e.map i) (e.map z) (e.map f) := by
  let ρ : Env M 3 := ⟨fun k => [i,z,f].get k,fun _ => f⟩
  exact (rd_entry0_sat_l W.1 ρ (.bound 0) (.bound 1) (.bound 2)).symm.trans
    ((delta0_image_l e.map e.inj e.full (rd_entry0_delta_l ..) ρ).trans
      (rd_entry0_sat_l ZE.1 (image_env_l e.map ρ) (.bound 0) (.bound 1) (.bound 2)))

include W ZE in
/-- When the two models literally share their Baire sets, the lower
coordinate-limit law implies the upper diagonal law used by the
tree compiler, on the checked image of the lower norm graph. In
particular, no choice axiom in the lower model and no preimage of the
upper ordinal sequence are used. -/
theorem scale_limit_of_same_reals {w κ U C R : M.Domain}
    (ba : Baire_d I w R) (baE : Baire_d J (e.map w) (e.map R))
    (sub : M.MemberSubset U R) (rel : M.IsSetRelation I C)
    (law : ScaleCoordinateLimit w κ U C) :
    ScaleLimitLaw (e.map w) (e.map κ) (e.map U) (e.map C) := by
  intro x h a fx fh fa diag
  have subE := (image_subset_iff_l e.map e.inj e.full).mpr sub
  have aR : Fn0_d (e.map w) (e.map R) a :=
    fa.retarget_l fun i y iy => subE y (fa.bound_l iy).2
  obtain ⟨a₀,fa₀,ae⟩ := real_sequence_image_of_same_reals W ZE e ba baE aR
  obtain ⟨x₀,xr,xe⟩ := (e.full R x).mp ((baE.2 x).mpr (fn0_function_l (ZF.modelsKP ZE) fx))
  subst a x
  have faU : Fn0_d w U a₀ := fa₀.retarget_l fun i y iy =>
    e.mem.mp (fa.bound_l ((scale_coordinate_entry W ZE e i y a₀).mp iy)).2
  apply e.mem.mpr
  apply law x₀ a₀ (fn0_of_function_l (ZF.modelsKP W) ((ba.2 x₀).mp xr)) faU
  intro i iw
  obtain ⟨z,_,iz⟩ := ((ba.2 x₀).mp xr).2.2 i iw
  obtain ⟨b,bκ,ib⟩ := fh.2.1 (e.map i) (e.mem.mpr iw)
  obtain ⟨b₀,b₀κ,rfl⟩ := (e.full κ b).mp bκ
  obtain ⟨m,suc,mw⟩ := ba.1.1.2 i iw
  refine ⟨z,b₀,m,iz,b₀κ,mw,?_⟩
  intro n nw mn y ny
  have ni : E.mem (e.map i) (e.map n) := e.mem.mpr (mn i suc.predecessor_mem)
  have ey := (scale_coordinate_entry W ZE e n y a₀).mp ny
  obtain ⟨g,yg,read⟩ := diag (e.map n) (e.mem.mpr nw) (e.map y) ey
  obtain ⟨y₀,g₀,l,ey₀,rfl⟩ := (image_entries_l e.map e.full rel (e.map y) g).mp yg
  have eyy := e.inj ey₀
  subst y₀
  obtain ⟨realbit,normbit⟩ := read (e.map i) ni (e.map z) (e.map b₀)
    ((scale_coordinate_entry W ZE e i z x₀).mp iz) ib
  exact ⟨g₀,l,(scale_coordinate_entry W ZE e i z y).mpr realbit,
    (scale_coordinate_entry W ZE e i b₀ g₀).mpr normbit⟩

#print axioms scale_limit_of_same_reals
end UltimateL.Intro.WeakCollapse

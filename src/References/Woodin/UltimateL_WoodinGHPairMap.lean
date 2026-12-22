import UltimateL_WoodinGHGraphTest
import UltimateL_WoodinLocalWadge

/-! A fixed right coordinate in the coding convention gives a
continuous map on Baire space, even for internally finite prefixes. -/
namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel InnerModel.Relative Internal Descriptive LargeCardinal FilterZF Pmax
open UltimateL.Sealing UltimateL.Sealing.Measure
open UltimateL.Intro.Remark44.Bounded
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "J" => kp_pair_l (ZF.modelsKP Z)
open UltimateL.Sealing.Reduction
include Z

theorem gh_pair_same_digit {ω f g x u b y v i : M.Domain} (idx : Kc_index_d J ω f g)
    (xf : Fn0_d ω ω x) (bf : Fn0_d ω ω b) (left : GhCodePair ω f g x b y)
    (right : GhCodePair ω f g u b v) (iw : M.mem i ω)
    (same : ∀ d, Rd_entry_d i d x → Rd_entry_d i d u) :
    ∀ j, Rd_entry_d i j y → Rd_entry_d i j v := by
  intro j ij
  obtain ⟨a,aw,ia⟩ := xf.2.1 i iw
  obtain ⟨c,cw,ic⟩ := bf.2.1 i iw
  obtain ⟨k,kw,ik⟩ := right.1.2.1 i iw
  have jw := (left.1.bound_l ij).2
  have l := (idx.read j a c).mp (left.2 i iw a aw c cw j jw ia ic ij)
  have r := (idx.read k a c).mp (right.2 i iw a aw c cw k kw (same a ia) ic ik)
  exact (oc_pair_unique_l J Z r.2.2 l.2.2) ▸ ik

theorem gh_pair_unique {ω f g x b y v : M.Domain} (idx : Kc_index_d J ω f g)
    (xf : Fn0_d ω ω x) (bf : Fn0_d ω ω b)
    (left : GhCodePair ω f g x b y) (right : GhCodePair ω f g x b v) : y = v := by
  apply left.1.ext_l Z.1 right.1
  intro i iw
  obtain ⟨j,_,ij⟩ := left.1.2.1 i iw
  exact ⟨j,ij,gh_pair_same_digit Z idx xf bf left right iw (fun _ => id) j ij⟩

theorem gh_pair_map {ω R f g b : M.Domain} (real : Baire_d J ω R)
    (idx : Kc_index_d J ω f g) (br : M.mem b R) :
    ∃ h, Map (M := M) ω R h ∧ ∀ x y, Rd_entry_d x y h → GhCodePair ω f g x b y := by
  let k := ZF.modelsKP Z
  have bf := fn0_of_function_l k ((real.2 b).mp br)
  obtainₛ (point) h,fn,spec := ⟪x ∈ R ↦ y ∈ R | y ∈ R ∧ GhCodePair(ω,f,g,x,b,y)⟫ using J
  case total =>
    intro x xr
    obtain ⟨y,pair⟩ := gh_codePair_exists Z real.1 idx (fn0_of_function_l k ((real.2 x).mp xr)) bf
    exact ⟨y,(real.2 y).mpr (fn0_function_l k pair.1),pair⟩
  case unique =>
    intro x xr y v hy hv
    exact gh_pair_unique Z idx (fn0_of_function_l k ((real.2 x).mp xr)) bf hy.2 hv.2
  refine ⟨h,⟨fn0_of_function_l k fn,?_⟩,fun x y xy => ((spec x y).mp xy).2.2⟩
  intro x xr y _ xy i iw
  obtain ⟨n,sn,nw⟩ := real.1.1.2 i iw
  refine ⟨n,nw,?_⟩
  intro u _ v _ uv near
  exact gh_pair_same_digit Z idx (fn0_of_function_l k ((real.2 x).mp xr)) bf
    ((spec x y).mp xy).2.2 ((spec u v).mp uv).2.2 iw (near i sn.predecessor_mem)

theorem gh_pair_section_reduces {ω R f g b E P : M.Domain} (real : Baire_d J ω R)
    (idx : Kc_index_d J ω f g) (br : M.mem b R)
    (read : ∀ a b, Rd_entry_d a b P ↔ M.mem a R ∧ M.mem b R ∧
      ∃ c, GhCodePair ω f g a b c ∧ M.mem c E) :
    ∃ D, (∀ a, M.mem a D ↔ Rd_entry_d a b P) ∧ Reduces (M := M) ω R D E := by
  obtainₛ D,rd := ⟪a ∈ R | rd_entry0_sat_l(a,b,P)⟫
  have law a : M.mem a D ↔ Rd_entry_d a b P :=
    (rd a).trans (and_iff_right_of_imp (fun h => ((read a b).mp h).1))
  obtain ⟨h,m,hit⟩ := gh_pair_map Z real idx br
  refine ⟨D,law,h,m,?_⟩
  intro a ar y _ ay
  rw [law,read]
  constructor
  · rintro ⟨_,_,c,pair,ce⟩
    have same := gh_pair_unique Z idx (fn0_of_function_l (ZF.modelsKP Z) ((real.2 a).mp ar))
      (fn0_of_function_l (ZF.modelsKP Z) ((real.2 b).mp br)) pair (hit a y ay)
    exact same ▸ ce
  · exact fun ye => ⟨ar,br,y,hit a y ay,ye⟩

#print axioms gh_pair_map
#print axioms gh_pair_section_reduces
end UltimateL.Intro.RankMarker

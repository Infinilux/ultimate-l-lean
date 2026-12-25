import UltimateL_WoodinSTNamedValues

/-! From a single uniform choice of enumerating names, recover all
local rows for the same S-degree value table V. -/
namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel InnerModel.Relative Internal Descriptive LargeCardinal FilterZF Pmax
open UltimateL.Intro UltimateL.Sealing UltimateL.Sealing.Reduction UltimateL.Intro.Wadge
open UltimateL.Intro.Remark44.Bounded UltimateL.Intro.WeakCollapse
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K


variable {w R θ H S F G L i j n x b a e z d c P Y V D η ξ : M.Domain}
    {π : M.Domain → M.Domain}
    (real : Baire_d J w R) (ad : AD_d J) (dc : Dc_d J w)
    (card : M.IsCardinal J η) (we : M.mem w η)
    (hh : H_d J η H) (xe : M.mem ξ η) (sub : M.MemberSubset S ξ)
    (atls : GhSTAtlas Z w R θ H Y P F π)
    (choice : GhSTChoice Z w R θ H S F G)
    (table : ∀ i x a, GhSTValue (M:=M) L i x a ↔
      M.mem i R ∧ M.mem x R ∧ GhSTSelected (M:=M) w F G i x a)

include atls choice in
theorem gh_st_selected_iff (xb : Rd_entry_d x b G) :
    GhSTSelected (M:=M) w F G i x a ↔ GhSTEntry (M:=M) w i (π b) a := by
  have be := atls.read b (choice.graph.bound_l xb).2
  refine ⟨?_,fun hit => ⟨b,π b,xb,be,hit⟩⟩
  rintro ⟨y,e,xy,ye,hit⟩
  obtain rfl := (fn0_function_l K choice.graph).1.2 _ _ _ xb xy
  rw [(fn0_function_l K atls.map.function).1.2 _ _ _ be ye]
  exact hit

include real ad dc card we hh xe sub atls choice table in
set_option maxHeartbeats 1250000 in
theorem gh_st_selected_rows
    (values : ∀ d a, Rd_entry_d d a V → GhLarsonDegreeValue ghLarsonOmegaTwoSchema
      ⟨fun _ => w,fun _ => w⟩ S R d a) : GhSTLocalRows (M:=M) w S R V L := by
  obtain ⟨z,ez,zw⟩ := real.1.1.1
  have typed b x (xb : Rd_entry_d x b G) : ∃ c, GhSTOnto (M:=M) w c (π b) := by
    have en := (gh_st_named_row Z atls (choice.graph.bound_l xb).2).mp (choice.good _ _ xb)
    obtain ⟨_,_,_,_,c,_,_,onto⟩ := en
    exact ⟨c,onto⟩
  have pv x d c b (xr : M.mem x R) (dx : GhSDegree S R x d)
      (val : Rd_entry_d d c V) (xb : Rd_entry_d x b G) : GhSTOnto (M:=M) w c (π b) :=
    (gh_st_named_enum_iff Z real ad dc card we hh xe sub atls xr dx (values _ _ val)
      (choice.graph.bound_l xb).2).mp (choice.good _ _ xb)
  constructor
  · intro i ir x xr
    obtain ⟨b,_,xb⟩ := choice.graph.2.1 _ xr
    obtain ⟨c,onto⟩ := typed b x xb
    obtain ⟨n,nw,zn⟩ := ((real.2 _).mp ir).2.2 _ zw
    obtain ⟨a,_,na⟩ := onto.1.2.1 _ nw
    exact ⟨a,(table i x a).mpr ⟨ir,xr,(gh_st_selected_iff Z atls choice xb).mpr
      ⟨n,nw,(gh_st_digit_iff Z ez zw).mpr zn,na⟩⟩⟩
  · intro i x a a' ia ia'
    obtain ⟨ir,xr,h⟩ := (table _ _ _).mp ia
    obtain ⟨b,_,xb⟩ := choice.graph.2.1 _ xr
    obtain ⟨c,onto⟩ := typed b x xb
    obtain ⟨n,_,digit,na⟩ := (gh_st_selected_iff Z atls choice xb).mp h
    obtain ⟨m,_,d',ma⟩ := (gh_st_selected_iff Z atls choice xb).mp ((table _ _ _).mp ia').2.2
    obtain rfl := ((real.2 _).mp ir).1.2 _ _ _ ((gh_st_digit_iff Z ez zw).mp digit)
      ((gh_st_digit_iff Z ez zw).mp d')
    exact (fn0_function_l K onto.1).1.2 _ _ _ na ma
  · intro i x d c a _ xr dx val ia
    obtain ⟨b,_,xb⟩ := choice.graph.2.1 _ xr
    obtain ⟨_,_,_,na⟩ := (gh_st_selected_iff Z atls choice xb).mp ((table _ _ _).mp ia).2.2
    exact ((pv x d c b xr dx val xb).1.bound_l na).2
  obtain ⟨A,af,read⟩ := gh_st_digit_list Z real
  refine ⟨A,af,?_⟩
  intro x d c a xr dx val ac
  obtain ⟨b,_,xb⟩ := choice.graph.2.1 _ xr
  obtain ⟨n,nw,na⟩ := (pv x d c b xr dx val xb).2 _ ac
  obtain ⟨i,ir,ni⟩ := af.2.1 _ nw
  exact ⟨n,i,ni,(table i x a).mpr ⟨ir,xr,(gh_st_selected_iff Z atls choice xb).mpr
    ⟨n,nw,read _ _ ni,na⟩⟩⟩

#print axioms gh_st_selected_iff
#print axioms gh_st_selected_rows
end UltimateL.Intro.RankMarker

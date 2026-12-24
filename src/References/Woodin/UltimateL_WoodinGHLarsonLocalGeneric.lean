import UltimateL_WoodinGHLarsonLocalName

/-! A full local name has a value in every internal generic filter,
and that value satisfies the original Boolean root. -/
namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory
open Definitional.Project InnerModel Internal Descriptive
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K

include Z in
theorem gh_larson_local_generic_value_exists {w X T H L F S U P Q B τ Y G : M.Domain}
    (realX : ∀ x, M.mem x X → Fn0_d w w x)
    (fam : GhLarsonLocalFamily Z w X T H L F S)
    (code : GhLarsonPartitionForcing Z w X S U P Q B)
    (name : ∀ p i a, GhLarsonNamePair τ p i a ↔ GhLarsonDecidesDigit P w p i a)
    (sy : M.MemberSubset S Y) (g : GhLarsonSetFilter X P Q B Y G) :
    ∃ x, Fn0_d w w x ∧ GhLarsonValueOn w τ G x := by
  obtainₛ W,ww := ⟪w × w⟫ using J
  obtainₛ x,xx := ⟪u ∈ W | ∃ i ∈ w, ∃ a ∈ w,
    kpair0_sat_l(u,i,a) ∧ ∃ p ∈ G, GhLarsonNamePair(τ,p,i,a)⟫ using J
  have vx : GhLarsonValueOn w τ G x := by
    intro i a
    constructor
    · rintro ⟨u,hu,ux⟩
      obtain ⟨_,j,jw,b,_,hv,p,pg,pa⟩ := (xx u).mp ux
      obtain ⟨rfl,rfl⟩ := J.injective hu hv
      exact ⟨jw,p,pg,pa⟩
    · rintro ⟨iw,p,pg,pa⟩
      have aw := ((name p i a).mp pa).2.2.1
      obtain ⟨u,hu⟩ := J.total i a
      exact ⟨u,hu,(xx u).mpr ⟨(ww u).mpr ⟨i,iw,a,aw,hu⟩,i,iw,a,aw,hu,p,pg,pa⟩⟩
  refine ⟨x,⟨?_,?_,?_⟩,vx⟩
  · intro u ux
    exact (ww u).mp ((xx u).mp ux).1
  · intro i iw
    obtain ⟨Parts,ps,dp⟩ := fam.digit i iw
    obtain ⟨D,dd⟩ := (code.rowDomain Parts).mp ps
    obtain ⟨p,pg,pd⟩ := g.isFilter.2.2.2.2.2 Parts (sy Parts ps) D dd
    obtain ⟨a,pa⟩ := (gh_larson_local_digit_row Z code name iw dp dd).mp pd
    exact ⟨a,((name p i a).mp pa).2.2.1,(vx i a).mpr ⟨iw,p,pg,pa⟩⟩
  · intro i _ a _ b _ xa xb
    obtain ⟨_,p,pg,pa⟩ := (vx i a).mp xa
    obtain ⟨_,q,qg,qb⟩ := (vx i b).mp xb
    obtain ⟨y,yX,yp,yq⟩ := gh_larson_set_filter_point g pg qg
    exact (fn0_function_l K (realX y yX)).1.2 i a b
      (((name p i a).mp pa).2.2.2 y yp) (((name q i b).mp qb).2.2.2 y yq)

include Z in
theorem gh_larson_local_generic_chart {w Wds X δ T H L F r : M.Domain}
    (hw : M.IsOmega w) (fs : Fseq_space_d J w w Wds) (graph : GhLarsonCylinderDiagram Z Wds T H L F)
    (ord : M.IsOrdinal δ) (sub : M.MemberSubset T δ)
    (realX : ∀ x, M.mem x X → Fn0_d w w x)
    (rt : M.mem r T) (allX : ∀ x, M.mem x X → GhLarsonNodeSat Z T H L F r x) :
    ∃ S U P Q B τ Y,
      GhLarsonLocalFamily Z w X T H L F S ∧
      GhLarsonPartitionForcing Z w X S U P Q B ∧
      (∀ p i a, GhLarsonNamePair τ p i a ↔ GhLarsonDecidesDigit P w p i a) ∧
      M.MemberSubset S Y ∧ M.MemberSubset P Y ∧
      (∀ x, M.mem x X → ∃ G, GhLarsonFilterOn P Q B Y G ∧ GhLarsonValueOn w τ G x) ∧
      (∀ G, GhLarsonFilterOn P Q B Y G →
        ∃ y, Fn0_d w w y ∧ GhLarsonValueOn w τ G y ∧ GhLarsonNodeSat Z T H L F r y) := by
  obtain ⟨S,U,P,Q,B,fam,code⟩ := gh_larson_local_partition_code Z (H:=H) (L:=L) (F:=F) ord sub realX
  obtain ⟨τ,name⟩ := gh_larson_local_name_exists Z P w
  obtainₛ Kset,kk := ⟪{S,P}⟫
  obtainₛ Y,yy := ⟪⋃Kset⟫
  have sy : M.MemberSubset S Y := fun u h => (yy u).mpr ⟨S,(kk S).mpr (.inl rfl),h⟩
  have py : M.MemberSubset P Y := fun u h => (yy u).mpr ⟨P,(kk P).mpr (.inr rfl),h⟩
  refine ⟨S,U,P,Q,B,τ,Y,fam,code,name,sy,py,?_,?_⟩
  · intro x xx
    obtain ⟨G,g,point⟩ := gh_larson_partition_point_filter Z code hw fam.parts xx py
    exact ⟨G,g,gh_larson_local_point_value Z hw (realX x xx) xx fam code name point⟩
  · intro G g
    have g' : GhLarsonSetFilter X P Q B Y G :=
      ⟨g,fun _ => gh_larson_partition_forcing_condition Z code,
        fun p q _ _ pq => ((code.order p q).mp pq).2.2⟩
    obtain ⟨y,yf,v⟩ := gh_larson_local_generic_value_exists Z realX fam code name sy g'
    refine ⟨y,yf,v,gh_larson_local_partition_value Z hw fs graph fam code g' sy realX yf v ?_ rt allX⟩
    intro p i a _ pa
    exact ((name p i a).mp pa).2.2.2

#print axioms gh_larson_local_generic_value_exists
#print axioms gh_larson_local_generic_chart
end UltimateL.Intro.RankMarker

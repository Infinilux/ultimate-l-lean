import ColumnPositiveGenericDecides
namespace UltimateL.RouteCol
open YesMetaZFC.SetTheory Definitional.Project InnerModel InnerModel.Relative Descriptive Internal Pmax LargeCardinal FilterZF
open YesMetaZFC.Model.Forcing.Internal UltimateL.Sealing UltimateL.Intro UltimateL.HODSeat.RelativeDegree
variable {M E : Structure.{0}} (Z : M.Models ZF) (ZE : E.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K

include Z ZE in
theorem positive_generic_filter {w R S P L : M.Domain}
    (real : Baire_d J w R) (e : FullMap M E) {H : E.Domain}
    (pc : ∀ p,M.mem p P ↔ M.MemberSubset p R ∧ RelPositive R S p)
    (order : ∀ p q,Rd_entry_d p q L ↔ M.mem p P ∧ M.mem q P ∧ M.MemberSubset p q)
    (hsub : E.MemberSubset H (e.map P))
    (gen : Generic_d M P L P (fun p=>E.mem (e.map p) H)) :
    ∃ U,IsFilter_d (ℳ:=E) (e.map R) U ∧ Proper_d (ℳ:=E) U ∧
      (∀ A,E.mem A U ↔ E.MemberSubset A (e.map R) ∧ ∃ p,E.mem p H ∧ E.MemberSubset p A) ∧
      (∀ A,M.MemberSubset A R →
        E.mem (e.map A) U ∨ (∃ p,E.mem (e.map p) H ∧ ∀ x,M.mem x p → ¬ M.mem x A)) := by
  let R' := e.map R
  obtainₛ U,ur := ⟪A ∈ 𝒫(R') | ∃ p ∈ H,p ⊆ A⟫
  have hread A : E.mem A U ↔ E.MemberSubset A R' ∧ ∃ p,E.mem p H ∧ E.MemberSubset p A := ur A
  have hpos {p} (ph : E.mem p H) : ∃ q,E.mem (e.map q) H ∧ e.map q=p ∧ M.mem q P := by
    obtain ⟨q,qP,eq⟩ := (e.full P p).mp (hsub p ph)
    exact ⟨q,eq.symm ▸ ph,eq,qP⟩
  have subset {a b : M.Domain} (ab : M.MemberSubset a b) : E.MemberSubset (e.map a) (e.map b) :=
    (image_subset_iff_l e.map e.inj e.full).mpr ab
  have pR {p} (ph : E.mem p H) : E.MemberSubset p R' := by
    obtain ⟨q,_,rfl,qP⟩ := hpos ph
    exact subset ((pc q).mp qP).1
  have filt : IsFilter_d (ℳ:=E) R' U := by
    refine ⟨fun A au=>((hread A).mp au).1,?_,?_,?_⟩
    · obtain ⟨p,ph⟩ := gen.inhabited
      exact (hread R').mpr ⟨fun _ h=>h,e.map p,ph,pR ph⟩
    · intro A B au ab br
      obtain ⟨_,p,ph,pa⟩ := (hread A).mp au
      exact (hread B).mpr ⟨br,p,ph,fun x xp=>ab x (pa x xp)⟩
    · intro A B au bu
      obtain ⟨ar,p,ph,pa⟩ := (hread A).mp au
      obtain ⟨br,q,qh,qb⟩ := (hread B).mp bu
      obtain ⟨p₀,p₀h,rfl,pP⟩ := hpos ph
      obtain ⟨q₀,q₀h,rfl,qP⟩ := hpos qh
      obtain ⟨r,rh,rp,rq⟩ := gen.directed p₀ q₀ p₀h q₀h
      obtainₛ C,cr := ⟪x ∈ A | x ∈ B⟫
      refine ⟨C,(hread C).mpr ⟨fun x xc=>ar x ((cr x).mp xc).1,e.map r,rh,?_⟩,
        fun x xc=>((cr x).mp xc).1,fun x xc=>((cr x).mp xc).2⟩
      intro x xr
      exact (cr x).mpr ⟨pa x (subset ((order r p₀).mp rp).2.2 x xr),
        qb x (subset ((order r q₀).mp rq).2.2 x xr)⟩
  have proper : Proper_d (ℳ:=E) U := by
    intro A au
    obtain ⟨_,p,ph,pa⟩ := (hread A).mp au
    obtain ⟨q,qh,rfl,qP⟩ := hpos ph
    obtain ⟨z,_,zw⟩ := real.1.1.1
    obtain ⟨c,cf,_⟩ := fn0_constant_l K (A:=w) zw
    have rr := (real.2 c).mpr (fn0_function_l K cf)
    obtain ⟨x,_,xq,_⟩ := ((pc q).mp qP).2 c rr
    exact ⟨e.map x,pa _ (e.mem.mpr xq)⟩
  refine ⟨U,filt,proper,hread,?_⟩
  intro A asub
  rcases positive_generic_decides Z real pc order gen (A:=A) with ⟨p,pg,pa⟩|no
  · exact .inl ((hread _).mpr ⟨subset asub,e.map p,pg,subset pa⟩)
  · exact .inr no

#print axioms positive_generic_filter
end UltimateL.RouteCol

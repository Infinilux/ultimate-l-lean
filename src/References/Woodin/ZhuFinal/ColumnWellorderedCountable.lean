import ColumnFineConstant
namespace UltimateL.RouteCol
open YesMetaZFC.SetTheory Definitional.Project InnerModel InnerModel.Relative Descriptive Internal Pmax LargeCardinal FilterZF
open YesMetaZFC.Model.Forcing.Internal UltimateL.Sealing
open UltimateL.Intro UltimateL.Intro.RankMarker UltimateL.Intro.Wadge UltimateL.Intro.WeakCollapse
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K

set_predicate LeastOutside / leastOutside_m (α A e H a) in M :=
  ⟪a ∈ A ∧ a ∉ H ∧ ∃ n ∈ α, rd_entry0_sat_l(n,a,e) ∧
    ∀ i ∈ n, ∀ b ∈ A, rd_entry0_sat_l(i,b,e) → b ∈ H⟫

theorem ordinal_enumerated_real_set_countable {w R A α e : M.Domain}
    (real : Baire_d J w R) (ad : AD_d J) (dc : Dc_d J w)
    (sub : M.MemberSubset A R) (ord : M.IsOrdinal α)
    (fn : M.IsSetFunctionFromTo J e α A) (onto : M.IsSetSurjectiveOnto J e α A)
    {a₀ : M.Domain} (a₀A : M.mem a₀ A) :
    ∃ f,Fn0_d w A f ∧ M.IsSetSurjectiveOnto J f w A := by
  obtain ⟨D,U,_,_,pow,ult,cc,fine,counted⟩ := gh_martin_od Z real ad dc
  obtainₛ (point) F,ff,fr := ⟪H ∈ D ↦ a ∈ R |
    LeastOutside(α,A,e,H,a) ∨ (A ⊆ H ∧ a = a₀)⟫ using J
  case value =>
    intro H hD
    by_cases all : M.MemberSubset A H
    · refine ⟨a₀,sub a₀ a₀A,.inr ⟨all,rfl⟩,?_⟩
      intro b hit
      exact hit.elim (fun bl=>(bl.2.1 (all b bl.1)).elim) fun h=>h.2.symm
    · obtain ⟨a,aA,no⟩ : ∃ a,M.mem a A ∧ ¬ M.mem a H := by
        apply Classical.byContradiction
        intro none
        exact all (fun a aA=>Classical.byContradiction fun no=>none ⟨a,aA,no⟩)
      obtain ⟨n,na,ne⟩ := onto a aA
      obtainₛ I₀,ir := ⟪i ∈ α | ∃ b ∈ A, rd_entry0_sat_l(i,b,e) ∧ b ∉ H⟫
      obtain ⟨j,jI,min⟩ := KP.mem_minimal_exists_d K ⟨n,(ir n).mpr ⟨na,a,aA,ne,no⟩⟩
      obtain ⟨ja,b,bA,jb,bh⟩ := (ir j).mp jI
      have low (i : M.Domain) (ij : M.mem i j) (c : M.Domain) (cA : M.mem c A) (ic : Rd_entry_d i c e) : M.mem c H := by
        apply Classical.byContradiction
        intro ch
        exact min i ((ir i).mpr ⟨ord.transitive j ja i ij,c,cA,ic,ch⟩) ij
      refine ⟨b,sub b bA,.inl ⟨bA,bh,j,ja,jb,low⟩,?_⟩
      intro c hit
      rcases hit with ⟨cA,ch,k,ka,kc,prev⟩|⟨bad,_⟩
      · rcases KP.ordinal_trichotomy_l K (ord.mem ja) (ord.mem ka) with eq|jk|kj
        · subst k; exact fn.1.2 j b c jb kc
        · exact (bh (prev j jk b bA jb)).elim
        · exact (ch (low k kj c cA kc)).elim
      · exact (all bad).elim
  obtain ⟨r,B,rr,bu,br⟩ := cc_real_constant Z real ult cc ff
  obtain ⟨C,cu,cr⟩ := fine r rr
  obtain ⟨L,lu,lr⟩ := counted
  obtain ⟨K',ku,kb,kc⟩ := ult.1.2.2.2 B C bu cu
  obtain ⟨J',ju,jk,jl⟩ := ult.1.2.2.2 K' L ku lu
  obtain ⟨H,hj⟩ := ult.2.1 J' ju
  have hrH := cr H (kc H (jk H hj))
  have all : M.MemberSubset A H := by
    obtain ⟨_,hit⟩ := (br H).mp (kb H (jk H hj))
    rcases ((fr H r).mp hit).2 with bad|good
    · exact (bad.2.1 hrH).elim
    · exact good.1
  obtain ⟨_,g,gf,go⟩ := lr H (jl H hj)
  obtainₛ (point) f,fF,read := ⟪i ∈ w ↦ a ∈ A |
    ∃ y, rd_entry0_sat_l(i,y,g) ∧ ((y ∈ A ∧ a = y) ∨ (y ∉ A ∧ a = a₀))⟫ using J
  case value =>
    intro i iw
    obtain ⟨y,yH,iy⟩ := (fn0_function_l K gf).2.2 i iw
    by_cases ya : M.mem y A
    · refine ⟨y,ya,⟨y,iy,.inl ⟨ya,rfl⟩⟩,?_⟩
      rintro b ⟨z,iz,hit⟩
      obtain rfl := (fn0_function_l K gf).1.2 i y z iy iz
      exact hit.elim (fun h=>h.2.symm) (fun h=>(h.1 ya).elim)
    · refine ⟨a₀,a₀A,⟨y,iy,.inr ⟨ya,rfl⟩⟩,?_⟩
      rintro b ⟨z,iz,hit⟩
      obtain rfl := (fn0_function_l K gf).1.2 i y z iy iz
      exact hit.elim (fun h=>(ya h.1).elim) (fun h=>h.2.symm)
  refine ⟨f,fn0_of_function_l K fF,fun a aA=>?_⟩
  obtain ⟨i,iw,ia⟩ := go a (all a aA)
  exact ⟨i,iw,(read i a).mpr ⟨iw,⟨a,ia,.inl ⟨aA,rfl⟩⟩⟩⟩
#print axioms ordinal_enumerated_real_set_countable
end UltimateL.RouteCol

import UltimateL_WoodinGHPackGraph

/-! Read each row by extensionality. The same bounded formula works at
all ranks, including successor levels whose predecessor has cofinality omega. -/


namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel Internal Descriptive LargeCardinal FilterZF Ideal
open UltimateL.Sealing UltimateL.Sealing.Measure
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K

open UltimateL.Sealing.Reduction UltimateL.Intro.Wadge UltimateL.Intro.WeakCollapse
open UltimateL.Intro.Remark44.Bounded InnerModel.Relative

variable {S κ B C T F X Y a b w : M.Domain}
local_alias "P₀" => ZF.models_kpi_l Z

variable {A R : M.Domain} (real : Baire_d J w R) (wk : M.mem w κ)
    (reg : M.IsRegularCardinal J κ) (ar : M.MemberSubset A R) (seed : Seed (M := M) A R S)


variable {U : M.Domain} (ju : Ja_d (M:=M) S κ U)

open Pmax
variable {G H i j t v n r s x e p q z α E : M.Domain}

variable {D L P W V β f g y u l m d : M.Domain}

set_predicate GhPackRead / ghPackRead_m (w X H p) in M :=
  ⟪∃ i ∈ w, ∃ y ∈ X, kpair0_sat_l(p,i,y) ∧
    ∀ v ∈ X, v ∈ y ↔ rd_entry0_sat_l(i,v,H)⟫

theorem gh_pack_read_delta {n} (w X H p : Term n) :
    (ghPackRead_m w X H p).IsDelta0 :=
  .existsMem _ (.existsMem _ (.conj (kpair0_delta_l ..)
    (.forallMem _ (.iff (.mem _ _) (rd_entry0_delta_l ..)))))

variable (ff : M.IsSetFunctionFromTo J f w X)
    (code : ∀ p, M.mem p H ↔ GhPackEntry (M:=M) w X f p)

include ff code in
theorem gh_pack_row (iy : Rd_entry_d i y f) (vx : M.mem v X) :
    M.mem v y ↔ Rd_entry_d i v H := by
  constructor
  · intro vy
    obtain ⟨p,pair⟩ := J.total i v
    exact ⟨p,pair,(code p).mpr ⟨i,ff.input_mem_of_pairMember iy,v,vx,pair,y,
      ff.output_mem_of_pairMember iy,iy,vy⟩⟩
  rintro ⟨p,pair,ph⟩
  obtain ⟨j,_,u,_,pair',z,_,jz,uz⟩ := (code p).mp ph
  obtain ⟨rfl,rfl⟩ := kpair_injective_l M pair pair'
  exact (ff.1.2 _ _ _ jz iy) ▸ uz

include ff code in
theorem gh_pack_read (tx : M.TransitiveSet X) (p) :
    M.mem p f ↔ GhPackRead (M:=M) w X H p := by
  constructor
  · intro pf
    obtain ⟨i,y,pair⟩ := ff.1.1 p pf
    have iy : Rd_entry_d i y f := ⟨p,pair,pf⟩
    exact ⟨i,ff.input_mem_of_pairMember iy,y,ff.output_mem_of_pairMember iy,pair,
      fun _ => gh_pack_row Z ff code iy⟩
  rintro ⟨i,iw,y,yx,pair,h⟩
  obtain ⟨u,ux,iu⟩ := (fn0_of_function_l K ff).2.1 i iw
  have eq : y = u := by
    apply Z.1.eq_of_same_members
    intro v
    by_cases vx : M.mem v X
    · exact (h v vx).trans (gh_pack_row Z ff code iu vx).symm
    exact ⟨fun vy => (vx (tx y yx v vy)).elim,fun vu => (vx (tx u ux v vu)).elim⟩
  subst u
  obtain ⟨q,iq,qf⟩ := iu
  exact kpair_unique_l M Z.1 iq pair ▸ qf

#print axioms gh_pack_read_delta
#print axioms gh_pack_row
#print axioms gh_pack_read
end UltimateL.Intro.RankMarker

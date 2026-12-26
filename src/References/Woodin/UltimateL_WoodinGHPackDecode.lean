import UltimateL_WoodinGHPackTagging

/-! The entire sequence is recovered in one fixed level by bounded
separation, even when no lower bound on its cofinality is available. -/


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

variable {o h k c a' r' v' i' j' : M.Domain}

variable (lb : M.IsLimitOrdinal b) (tr : M.TransitiveSet S) (lev : Ja_d (M:=M) S b L)
    (tl : M.TransitiveSet L) (wl : M.mem w L) (xl : M.mem X L)
    (fl : M.mem f L) (gl : M.mem g L) (ol : M.mem o L) (dl : M.mem d L)

variable (tx : M.TransitiveSet X) (ff : M.IsSetFunctionFromTo J F w X)
    (row : ∀ {i y v}, Rd_entry_d i y F → M.mem v X →
      (M.mem v y ↔ ∃ t, M.mem t H ∧ GhPackTag (M:=M) w X f g o d i v t))

include tx ff row in
theorem gh_pack_value (p) :
    M.mem p F ↔ GhPackValue (M:=M) w X f g o d H p := by
  constructor
  · intro pf
    obtain ⟨i,y,pair⟩ := ff.1.1 p pf
    have iy : Rd_entry_d i y F := ⟨p,pair,pf⟩
    exact ⟨i,ff.input_mem_of_pairMember iy,y,ff.output_mem_of_pairMember iy,pair,
      fun _ => row iy⟩
  rintro ⟨i,iw,y,yx,pair,h⟩
  obtain ⟨u,ux,iu⟩ := (fn0_of_function_l K ff).2.1 i iw
  have eq : y = u := by
    apply Z.1.eq_of_same_members
    intro v
    by_cases vx : M.mem v X
    · exact (h v vx).trans (row iu vx).symm
    exact ⟨fun vy => (vx (tx y yx v vy)).elim,fun vu => (vx (tx u ux v vu)).elim⟩
  subst u
  obtain ⟨q,iq,qf⟩ := iu
  exact kpair_unique_l M Z.1 iq pair ▸ qf

include lb tr lev wl xl fl gl ol dl tx ff row in
set_option maxHeartbeats 2000000 in
theorem gh_pack_decode (pl : M.mem P L) (prod : M.IsCartesianProduct J P w X)
    (hl : M.mem H L) : M.mem F L := by
  let ψ : Delta0UnarySchema 7 := {
    code := closedₛ ghPackValue_m (.bound 1) (.bound 2) (.bound 3) (.bound 4)
      (.bound 5) (.bound 6) (.bound 7) .newest
    delta0 := deltaₛ gh_pack_value_delta .. }
  let ρ : Env M 7 := ⟨fun k => [w,X,f,g,o,d,H].get k,fun _ => w⟩
  have params : ∀ j, M.mem (ρ.bound j) L :=
    Fin.cases wl (Fin.cases xl (Fin.cases fl (Fin.cases gl
      (Fin.cases ol (Fin.cases dl (Fin.cases hl (fun j => j.elim0)))))))
  obtain ⟨G,gl',read⟩ := plain_jensen_limit_separation Z lb tr lev pl ψ ρ params
  have eq : G = F := by
    apply Z.1.eq_of_same_members
    intro p
    have val : M.mem p G ↔ M.mem p P ∧ GhPackValue (M:=M) w X f g o d H p := by
      rw [read]
      simp only [ψ,schema_eval,ghPackValue_sat_l Z.1]
      rfl
    rw [val,gh_pack_value Z tx ff row p]
    refine ⟨And.right,fun h => ⟨?_,h⟩⟩
    obtain ⟨i,iw,v,vx,pair,_⟩ := h
    exact (prod p).mpr ⟨i,iw,v,vx,pair⟩
  exact eq ▸ gl'

#print axioms gh_pack_value
#print axioms gh_pack_decode
end UltimateL.Intro.RankMarker

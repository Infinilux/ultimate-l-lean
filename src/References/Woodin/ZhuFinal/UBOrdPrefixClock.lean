import UBOrdSCSHighHom
import OrdGameContinuity
namespace UltimateL.HODSeat.UBScaleSource
open YesMetaZFC.SetTheory Definitional.Project InnerModel Internal Descriptive LargeCardinal FilterZF Ideal
open UltimateL.Intro.RankMarker UltimateL.RouteOrdGame
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K
variable {w γ R U π s t k l n m : M.Domain}

set_predicate OrdKnown / ordKnown_m (w R U π s k) in M using Z.1 :=
  ⟪∀ x ∈ U, ∀ y ∈ U, s ⊆ x → s ⊆ y → ∀ a ∈ R, ∀ b ∈ R,
    rd_entry0_sat_l(x,a,π) → rd_entry0_sat_l(y,b,π) → PrefixEq(k,w,a,b)⟫

set_predicate OrdClockChoice / ordClockChoice_m (w γ R U π s k) in M using Z.1 :=
  ⟪∃ n ∈ w, Fn0_d(n,γ,s) ∧ k ⊆ n ∧ OrdKnown(w,R,U,π,s,k) ∧
    ∀ l ∈ w, l ⊆ n → OrdKnown(w,R,U,π,s,l) → l ⊆ k⟫

theorem known_shrink (known : OrdKnown (M:=M) w R U π s k)
    (sub : M.MemberSubset l k) : OrdKnown (M:=M) w R U π s l := by
  intro x xu y yu sx sy a ar b br xa yb i il j jw
  exact known x xu y yu sx sy a ar b br xa yb i (sub i il) j jw

theorem known_extend (known : OrdKnown (M:=M) w R U π s k)
    (sub : M.MemberSubset s t) : OrdKnown (M:=M) w R U π t k := by
  intro x xu y yu tx ty
  exact known x xu y yu (fun i hi=>tx i (sub i hi)) (fun i hi=>ty i (sub i hi))

include Z in
theorem known_clock_exists (hw : M.IsOmega w) (nw : M.mem n w)
    (sf : Fn0_d n γ s) :
    ∃ k,M.mem k w ∧ OrdClockChoice (M:=M) w γ R U π s k := by
  classical
  have ow := hw.isOrdinal K
  by_cases all : OrdKnown (M:=M) w R U π s n
  · exact ⟨n,nw,n,nw,sf,fun _ h=>h,all,fun _ _ h _=>h⟩
  obtainₛ B,read := ⟪l ∈ w | l ⊆ n ∧ ¬ OrdKnown(w,R,U,π,s,l)⟫
  obtain ⟨j,jB,min⟩ := KP.mem_minimal_exists_d K ⟨n,(read n).mpr ⟨nw,fun _ h=>h,all⟩⟩
  obtain ⟨jw,jn,bad⟩ := (read j).mp jB
  have jne : ∃ i, M.mem i j := by
    apply Classical.byContradiction
    intro no
    exact bad (fun _ _ _ _ _ _ _ _ _ _ _ _ i ij _ _=>(no ⟨i,ij⟩).elim)
  obtain ⟨i,iw,suc⟩ := hw.exists_predecessor_of_mem_of_nonempty Z jw jne
  have in' : M.MemberSubset i n := fun a aa=>jn a ((suc a).mpr (.inl aa))
  have known : OrdKnown (M:=M) w R U π s i := Classical.byContradiction fun no=>
    min i ((read i).mpr ⟨iw,in',no⟩) suc.predecessor_mem
  refine ⟨i,iw,n,nw,sf,in',known,fun l lw ln hit a al=>?_⟩
  rcases ow.compare_eq_l Z.1 lw jw with eq|lj|jl
  · exact (bad (eq ▸ hit)).elim
  · rcases (suc l).mp lj with li|eq
    · exact (ow.mem iw).transitive l li a al
    · have r := Z.1.eq_of_same_members l i eq
      exact r ▸ al
  · exact (bad (known_shrink hit ((ow.mem lw).transitive.memberSubset jl))).elim

include Z in
theorem clock_choice_unique {i j : M.Domain} (iw : M.mem i w) (jw : M.mem j w)
    (a : OrdClockChoice (M:=M) w γ R U π s i)
    (b : OrdClockChoice (M:=M) w γ R U π s j) : i=j := by
  obtain ⟨n,_,nf,inn,ki,imax⟩ := a
  obtain ⟨m,_,mf,jm,kj,jmax⟩ := b
  obtain rfl := nf.domain_eq_l Z.1 mf
  have ij := jmax i iw inn ki
  have ji := imax j jw jm kj
  exact Z.1.eq_of_same_members i j fun x=>⟨ij x,ji x⟩

include Z in
theorem create_prefix_clock {F : M.Domain} (hw : M.IsOmega w)
    (finite : Fseq_space_d J w γ F) :
    ∃ L, Fn0_d F w L ∧
      ∀ s k, Rd_entry_d s k L ↔ M.mem s F ∧ M.mem k w ∧ OrdClockChoice (M:=M) w γ R U π s k := by
  obtainₛ (point) L,fn,law := ⟪s ∈ F ↦ k ∈ w | k ∈ w ∧ OrdClockChoice(w,γ,R,U,π,s,k)⟫ using J
  case total =>
    intro s sf
    obtain ⟨n,nw,f⟩ := (finite s).mp sf
    obtain ⟨k,kw,ch⟩ := known_clock_exists (γ:=γ) (R:=R) (U:=U) (π:=π) Z hw nw (fn0_of_function_l K f)
    exact ⟨k,kw,ch⟩
  case unique =>
    intro s _ i j hi hj
    exact clock_choice_unique Z hi.1 hj.1 hi.2 hj.2
  exact ⟨L,fn0_of_function_l K fn,law⟩

#print axioms known_clock_exists
#print axioms create_prefix_clock
end UltimateL.HODSeat.UBScaleSource

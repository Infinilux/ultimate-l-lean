import UltimateL_WoodinGHSelectedDelays
import UltimateL_WoodinGHResponseEquations

/-! Construct the actual Martin–Monk head color inside the same model
as the descending family. For each sign input its row system has a
unique native solution, so the head set is ordinary internal Separation. -/
namespace UltimateL.Intro.WeakCollapse
open YesMetaZFC.SetTheory
open Definitional.Project InnerModel Descriptive Internal
open UltimateL.Sealing.Reduction UltimateL.Intro.Category UltimateL.Intro.Wadge
universe u
variable {M : Structure.{u}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "I" => kp_pair_l K

set_predicate GhBitSelect / ghBitSelect_m (r d J N i f) in M :=
  ⟪(rd_entry0_sat_l(i,d,r) ∧ rd_entry0_sat_l(i,f,J)) ∨
    (¬rd_entry0_sat_l(i,d,r) ∧ rd_entry0_sat_l(i,f,N))⟫

set_predicate GhBitSolution / ghBitSolution_m (w R Y r d J N L) in M using I,Z.1 :=
  ⟪Formula.satisfies_isFunctionFromTo_iff(L,w,R) ∧
    ∀ i ∈ w, ∀ j ∈ w, Formula.satisfies_isSuccessor_iff(j,i) →
      ∀ f ∈ Y, GhBitSelect(r,d,J,N,i,f) → ∀ x ∈ R, ∀ y ∈ R,
        rd_entry0_sat_l(j,x,L) → rd_entry0_sat_l(i,y,L) → rd_entry0_sat_l(x,y,f)⟫

theorem gh_select_one_bit {w Y r d J N : M.Domain}
    (pos : M.IsSetFunctionFromTo I J w Y) (neg : M.IsSetFunctionFromTo I N w Y) :
    (∀ i, M.mem i w → ∃ f, M.mem f Y ∧ GhBitSelect (M := M) r d J N i f) ∧
    (∀ i f f', GhBitSelect (M := M) r d J N i f → GhBitSelect (M := M) r d J N i f' → f = f') := by
  constructor
  · intro i iw
    by_cases tag : Rd_entry_d (M := M) i d r
    · obtain ⟨f,fy,if'⟩ := pos.2.2 i iw
      exact ⟨f,fy,.inl ⟨tag,if'⟩⟩
    · obtain ⟨f,fy,if'⟩ := neg.2.2 i iw
      exact ⟨f,fy,.inr ⟨tag,if'⟩⟩
  · rintro i f f' (⟨bit,h⟩|⟨bit,h⟩) (⟨bit',h'⟩|⟨bit',h'⟩)
    · exact pos.1.2 _ _ _ h h'
    · exact (bit' bit).elim
    · exact (bit bit').elim
    · exact neg.1.2 _ _ _ h h'

/-- A real's bits select one of two native map sequences; the entire
solution chart is constructed internally by strict-delay iteration. -/
theorem gh_bit_solution_exists {w R Y r d J N : M.Domain}
    (real : Baire_d I w R)
    (pos : M.IsSetFunctionFromTo I J w Y) (neg : M.IsSetFunctionFromTo I N w Y)
    (oneDelay : ∀ i f, (Rd_entry_d (M := M) i f J ∨ Rd_entry_d (M := M) i f N) → GhOneDelay Z w R f) :
    ∃ L, GhBitSolution Z w R Y r d J N L := by
  have choose := gh_select_one_bit Z (r := r) (d := d) pos neg
  obtainₛ F,ff,read := ⟪i ∈ w ↦ f ∈ Y | f ∈ Y ∧ GhBitSelect(r,d,J,N,i,f)⟫ using I
  have slow i f (h : Rd_entry_d (M := M) i f F) : GhOneDelay Z w R f :=
    oneDelay i f (((read i f).mp h).2.2.elim (fun a => .inl a.2) (fun a => .inr a.2))
  obtain ⟨L,lf,eqn⟩ := gh_solve_response_equations Z real ff (fun i f h => (slow i f h).1)
    (fun i f p q x x' y y' h pw qp xy xy' near =>
      (slow i f h).2 p pw q ((real.1.1.2 p pw).elim fun _ ⟨s,sW⟩ => (s.eq Z.1 qp) ▸ sW) qp
        x ((slow i f h).1.input_mem_of_pairMember xy) x' ((slow i f h).1.input_mem_of_pairMember xy')
        y ((slow i f h).1.output_mem_of_pairMember xy) y' ((slow i f h).1.output_mem_of_pairMember xy') xy xy' near)
  refine ⟨L,lf,fun i iw j _ ji f fy h x xR y _ jx iy => ?_⟩
  have hF := (read i f).mpr ⟨iw,fy,h⟩
  obtain ⟨y',_,xy⟩ := (slow i f hF).1.2.2 x xR
  exact lf.1.2 i y' y (eqn i j f x y' ji hF jx xy) iy ▸ xy

/-- Uniqueness is on actual charts, not just on each finite fragment. -/
theorem gh_bit_solution_unique {w R Y r d J N L H : M.Domain}
    (real : Baire_d I w R)
    (pos : M.IsSetFunctionFromTo I J w Y) (neg : M.IsSetFunctionFromTo I N w Y)
    (oneDelay : ∀ i f, (Rd_entry_d (M := M) i f J ∨ Rd_entry_d (M := M) i f N) → GhOneDelay Z w R f)
    (left : GhBitSolution Z w R Y r d J N L) (right : GhBitSolution Z w R Y r d J N H) : L = H := by
  have choose := (gh_select_one_bit Z (r := r) (d := d) pos neg).1
  have all : ∀ p, M.mem p w → GhChartAgree (M := M) w R p L H := by
    apply real.1.induction (fun p => GhChartAgree (M := M) w R p L H)
    · obtainₛ C,read := ⟪p ∈ w | GhChartAgree(w,R,p,L,H)⟫
      exact ⟨C,read⟩
    · exact fun p empty _ _ _ _ _ _ _ _ k kp => (empty k kp).elim
    · intro p pw ih q qp i iw x xr y yr ix iy
      obtain ⟨j,ji,jw⟩ := real.1.1.2 i iw
      obtain ⟨u,ur,ju⟩ := left.1.2.2 j jw
      obtain ⟨v,vr,jv⟩ := right.1.2.2 j jw
      obtain ⟨f,fy,select⟩ := choose i iw
      have slow := oneDelay i f (select.elim (fun a => .inl a.2) (fun a => .inr a.2))
      obtain ⟨q',q'p,q'w⟩ := real.1.1.2 p pw
      obtain rfl := q'p.eq Z.1 qp
      exact slow.2 p pw q' q'w q'p u ur v vr x xr y yr
        (left.2 i iw j jw ji f fy select u ur x xr ju ix)
        (right.2 i iw j jw ji f fy select v vr y yr jv iy)
        (ih j jw u ur v vr ju jv)
  have rows i x y (ix : Rd_entry_d (M:=M) i x L) (iy : Rd_entry_d (M:=M) i y H) : x = y := by
    have iw := left.1.input_mem_of_pairMember ix
    have xr := left.1.output_mem_of_pairMember ix
    have yr := right.1.output_mem_of_pairMember iy
    have xf := (real.2 x).mp xr
    have yf := (real.2 y).mp yr
    refine Fn0_d.ext_l Z.1 (fn0_of_function_l K xf) (fn0_of_function_l K yf) ?_
    intro k kw
    obtain ⟨p,pk,pw⟩ := real.1.1.2 k kw
    obtain ⟨a,_,ka⟩ := xf.2.2 k kw
    exact ⟨a,ka,all p pw i iw x xr y yr ix iy k pk.predecessor_mem a ka⟩
  apply left.1.1.1.eq_of_pairMember_iff Z.1 right.1.1.1
  intro i x
  exact ⟨fun ix => by
    obtain ⟨y,_,iy⟩ := right.1.2.2 i (left.1.input_mem_of_pairMember ix)
    exact (rows i x y ix iy).symm ▸ iy,
    fun ix => by
      obtain ⟨y,_,iy⟩ := left.1.2.2 i (right.1.input_mem_of_pairMember ix)
      exact rows i y x iy ix ▸ iy⟩

/-- The head color is a real subset of the *same model*, definable
from the two solution tables, rather than externally chosen. -/
theorem gh_bit_head_exists {w R Y d J N z A : M.Domain}
    (real : Baire_d I w R) (_zw : M.mem z w)
    (pos : M.IsSetFunctionFromTo I J w Y) (neg : M.IsSetFunctionFromTo I N w Y)
    (oneDelay : ∀ i f, (Rd_entry_d (M := M) i f J ∨ Rd_entry_d (M := M) i f N) → GhOneDelay Z w R f) :
    ∃ Head, M.MemberSubset Head R ∧
      ∀ r, M.mem r R → ∀ L, GhBitSolution Z w R Y r d J N L → ∀ x,
        Rd_entry_d (M := M) z x L → (M.mem r Head ↔ M.mem x A) := by
  obtainₛ Head,read := ⟪r ∈ R | ∃ L, GhBitSolution(w,R,Y,r,d,J,N,L) ∧
    ∃ x ∈ R, rd_entry0_sat_l(z,x,L) ∧ x ∈ A⟫
  refine ⟨Head,fun r h => ((read r).mp h).1,fun r rr L sol x zx => ?_⟩
  constructor
  · intro mr
    obtain ⟨_,H,good,y,_,zy,ya⟩ := (read r).mp mr
    obtain rfl := gh_bit_solution_unique Z real pos neg oneDelay sol good
    exact sol.1.1.2 _ _ _ zy zx ▸ ya
  · intro xa
    exact (read r).mpr ⟨rr,L,sol,x,sol.1.output_mem_of_pairMember zx,zx,xa⟩

#print axioms gh_bit_solution_exists
#print axioms gh_bit_solution_unique
#print axioms gh_bit_head_exists
end UltimateL.Intro.WeakCollapse

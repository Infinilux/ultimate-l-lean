import UltimateL_Intro_Shift
import UltimateL_SteelContinuous
/-! Internal continuous pasting on the disjoint first-digit pieces of Baire space.
Neither the input branch nor its arity has to be standard in the metatheory. -/
namespace UltimateL.Intro.RankMarker.SteelCaseTwo
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel Internal Descriptive
open UltimateL.Intro.Wadge UltimateL.Sealing.Reduction
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "I" => kp_pair_l K
set_predicate ArityJoin / arityJoin_m (w R o F Y) in M using Z.1 :=
  ⟪∀ x, x ∈ Y ↔ x ∈ R ∧ ∃ n ∈ w, ∃ u ∈ R, ∃ A, rd_entry0_sat_l(o,n,x) ∧
    Shift(w,x,u) ∧ rd_entry0_sat_l(n,A,F) ∧ u ∈ A⟫

/-- Given a sequence of continuous reductions to the *same* D, a single
actual continuous reduction handles the countable tagged union. -/
theorem paste_arity_rows {w R o F H D Q Q' : M.Domain}
    (real : Baire_d I w R) (zero : ∀ t, ¬ M.mem t o) (ow : M.mem o w)
    (rows : M.IsSetFunctionFromTo I F w Q)
    (maps : M.IsSetFunctionFromTo I H w Q')
    (item : ∀ n A f, Rd_entry_d (M:=M) n A F → Rd_entry_d n f H →
      Map (M:=M) w R f ∧ ∀ x, M.mem x R → ∀ y, M.mem y R → Rd_entry_d x y f →
        (M.mem x A ↔ M.mem y D)) :
    ∃ Y, ArityJoin (M:=M) w R o F Y ∧ Reduces (M:=M) w R Y D := by
  obtainₛ Y, code := ⟪x ∈ R | ∃ n ∈ w, ∃ u ∈ R, ∃ A, rd_entry0_sat_l(o,n,x) ∧
    Shift(w,x,u) ∧ rd_entry0_sat_l(n,A,F) ∧ u ∈ A⟫
  obtainₛ (point) p,pf,graph := ⟪x ∈ R ↦ y ∈ R | y ∈ R ∧ ∃ n ∈ w, ∃ u ∈ R, ∃ f,
    rd_entry0_sat_l(o,n,x) ∧ Shift(w,x,u) ∧ rd_entry0_sat_l(n,f,H) ∧ rd_entry0_sat_l(u,y,f)⟫ using I
  case total =>
    intro x xr
    obtain ⟨n,nw,xn⟩ := ((real.2 x).mp xr).2.2 o ow
    obtain ⟨u,ur,xu⟩ := shift_exists Z real xr
    obtain ⟨A,_,nA⟩ := rows.2.2 n nw
    obtain ⟨f,_,nf⟩ := maps.2.2 n nw
    obtain ⟨y,yr,uy⟩ := (fn0_function_l K (item n A f nA nf).1.1).2.2 u ur
    exact ⟨y,yr,n,nw,u,ur,f,xn,xu,nf,uy⟩
  case unique =>
    rintro x xr y y' ⟨_,n,nw,u,ur,f,xn,xu,nf,uy⟩ ⟨_,n',_,u',ur',f',xn',xu',nf',uy'⟩
    obtain rfl := ((real.2 x).mp xr).1.2 o n n' xn xn'
    obtain rfl := shift_unique Z real ur ur' xu xu'
    obtain rfl := maps.1.2 n f f' nf nf'
    obtain ⟨A,_,nA⟩ := rows.2.2 n nw
    exact (fn0_function_l K (item n A f nA nf).1.1).1.2 u y y' uy uy'
  have wo := real.1.isOrdinal K
  refine ⟨Y,code,p,⟨fn0_of_function_l K pf,?_⟩,?_⟩
  · intro x xr y yr xy i iw
    obtain ⟨_,_,n,nw,u,ur,f,xn,xu,nf,uy⟩ := (graph x y).mp xy
    obtain ⟨A,_,nA⟩ := rows.2.2 n nw
    obtain ⟨k,kw,decide⟩ := (item n A f nA nf).1.2 u ur y yr uy i iw
    obtain ⟨k',sk,kw'⟩ := real.1.1.2 k kw
    have ok' : M.mem o k' := by
      rcases wo.compare_eq_l Z.1 ow kw' with eq | lt | gt
      · exact False.elim (zero k (eq.symm ▸ sk.predecessor_mem))
      · exact lt
      · exact False.elim (zero k' gt)
    refine ⟨k',kw',?_⟩
    intro v vr t tr vt near
    obtain ⟨_,_,n',_,u',ur',f',vn',vu',nf',u't⟩ := (graph v t).mp vt
    obtain rfl := ((real.2 v).mp vr).1.2 o n n' (near o ok' n xn) vn'
    obtain rfl := maps.1.2 n f f' nf nf'
    apply decide u' ur' t tr u't
    intro a ak b ab
    have aw := wo.transitive k kw a ak
    have bw := ((real.2 u).mp ur).output_mem_of_pairMember ab
    obtain ⟨a',sa,aw'⟩ := real.1.1.2 a aw
    have ak' : M.mem a' k' := by
      rcases wo.compare_eq_l Z.1 aw' kw with eq | lt | gt
      · exact eq.symm ▸ sk.predecessor_mem
      · exact (sk a').mpr (.inl lt)
      · rcases (sa k).mp gt with ka | eq
        · exact False.elim (KP.mem_irrefl_d K k ((wo.mem kw).transitive a ak k ka))
        · exact False.elim (KP.mem_irrefl_d K k ((Z.1.eq_of_same_members k a eq).symm ▸ ak))
    exact (vu' a aw a' aw' sa b bw).mpr (near a' ak' b ((xu a aw a' aw' sa b bw).mp ab))
  · intro x xr y yr xy
    obtain ⟨_,_,n,nw,u,ur,f,xn,xu,nf,uy⟩ := (graph x y).mp xy
    obtain ⟨A,_,nA⟩ := rows.2.2 n nw
    have hit := (item n A f nA nf).2 u ur y yr uy
    constructor
    · intro h
      obtain ⟨_,n',_,u',ur',A',xn',xu',n'A,yes⟩ := (code x).mp h
      obtain rfl := ((real.2 x).mp xr).1.2 o n n' xn xn'
      obtain rfl := shift_unique Z real ur ur' xu xu'
      obtain rfl := rows.1.2 n A A' nA n'A
      exact hit.mp yes
    · exact fun h => (code x).mpr ⟨xr,n,nw,u,ur,A,xn,xu,nA,hit.mpr h⟩
end UltimateL.Intro.RankMarker.SteelCaseTwo

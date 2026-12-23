import UltimateL_WoodinGHSectionThread
import UltimateL_WoodinGHSwitchRows

/-! Read a tower from a real. At nonzero length the final digit
names the measure. At length zero maximality determines it. Invalid
digits use one available row of the right dimension. -/


namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel Internal Descriptive LargeCardinal FilterZF Ideal
open UltimateL.Sealing UltimateL.Sealing.Measure
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K
open UltimateL.Intro.WeakCollapse
variable {w R θ P Q H I T D L F N x y s t n m i U V X : M.Domain}
    (hw : M.IsOmega w) (dc : Dc_d J w) (pair : M.IsCartesianProduct J Q w P)
    (space : Fseq_space_d J w Q H) (idx : Fseq_space_d J w w I)

set_predicate GhRequested / ghRequested_m (w P D L n s U) in M using Z.1 :=
  ⟪U ∈ D ∧ GhPoolEntry(w,P,n,U) ∧
    ∀ i ∈ n, Formula.satisfies_isSuccessor_iff(n,i) →
      ∃ k, rd_entry0_sat_l(i,k,s) ∧ rd_entry0_sat_l(U,k,L)⟫

variable (inj : M.IsSetInjectionFromTo J L D w)

include hw inj in
theorem gh_requested_unique (nw : M.mem n w) (sf : Fn0_d n w s)
    (a : GhRequested (M := M) w P D L n s U)
    (b : GhRequested (M := M) w P D L n s V) : U = V := by
  rcases Internal.omega_cases_l K hw nw with zero|⟨i,_,succ⟩
  · obtain ⟨X,xs,u,_⟩ := a.2.1
    obtain ⟨Y,ys,v,_⟩ := b.2.1
    exact gh_root_filter Z zero xs u ys v
  obtain ⟨j,ij,uj⟩ := a.2.2 i succ.predecessor_mem succ
  obtain ⟨k,ik,vk⟩ := b.2.2 i succ.predecessor_mem succ
  obtain rfl := (fn0_function_l K sf).1.2 i _ _ ij ik
  exact inj.2 U V j uj vk

set_predicate GhFallback / ghFallback_m (w P D L N n s U) in M using Z.1 :=
  ⟪GhRequested(w,P,D,L,n,s,U) ∨ (rd_entry0_sat_l(n,U,N) ∧
    ¬ ∃ V, GhRequested(w,P,D,L,n,s,V))⟫

set_predicate GhPoolDecode / ghPoolDecode_m (w P D L N s U) in M using Z.1 :=
  ⟪∃ n ∈ w, Fn0_d(n,w,s) ∧ GhFallback(w,P,D,L,N,n,s,U)⟫

variable (base : Fn0_d w D N)
    (good : ∀ n U, Rd_entry_d n U N → GhPoolEntry (M := M) w P n U)

include hw idx inj base good in
theorem gh_decode_table :
    ∃ F, Fn0_d I D F ∧ GhRowLaw (M := M) w P F ∧
      ∀ s n U, M.mem n w → Fn0_d n w s → GhRequested (M := M) w P D L n s U →
        Rd_entry_d s U F := by
  have same {a b s} (u : Fn0_d a w s) (v : Fn0_d b w s) : a = b :=
    Structure.IsDomainOf.eq Z.1 (fn0_function_l K u).2.1 (fn0_function_l K v).2.1
  obtainₛ (point) F,ff,h := ⟪s ∈ I ↦ U ∈ D | GhPoolDecode(w,P,D,L,N,s,U)⟫ using J
  case value =>
    intro s si
    obtain ⟨n,nw,f⟩ := (idx s).mp si
    have sf := fn0_of_function_l K f
    by_cases hit : ∃ U, GhRequested (M := M) w P D L n s U
    · obtain ⟨U,u⟩ := hit
      refine ⟨U,u.1,⟨n,nw,sf,.inl u⟩,?_⟩
      rintro V ⟨m,_,sm,v⟩
      obtain rfl := same sf sm
      exact gh_requested_unique Z hw inj nw sf u (v.resolve_right fun bad => bad.2 ⟨U,u⟩)
    · obtain ⟨U,ud,nu⟩ := base.2.1 n nw
      refine ⟨U,ud,⟨n,nw,sf,.inr ⟨nu,hit⟩⟩,?_⟩
      rintro V ⟨m,_,sm,v⟩
      obtain rfl := same sf sm
      exact (fn0_function_l K base).1.2 n U V nu (v.resolve_left fun b => hit ⟨V,b⟩).1
  refine ⟨F,fn0_of_function_l K ff,?_,fun s n U nw sf u =>
    (h s U).mpr ⟨(idx s).mpr ⟨n,nw,fn0_function_l K sf⟩,n,nw,sf,.inl u⟩⟩
  intro s n U _ sf su
  obtain ⟨_,m,_,sm,v⟩ := (h s U).mp su
  obtain rfl := same sf sm
  exact v.elim (fun a => a.2.1) (fun a => good _ _ a.1)

#print axioms gh_requested_unique
#print axioms gh_decode_table
end UltimateL.Intro.RankMarker

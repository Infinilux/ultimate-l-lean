import UltimateL_PrelimChart
import UltimateL_PrelimTransfer
namespace UltimateL.Prelim
open YesMetaZFC.SetTheory
open YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.SetTheory.InnerModel
open YesMetaZFC.SetTheory.Stationary
open YesMetaZFC.SetTheory.Internal
open YesMetaZFC.Model.Forcing.Internal
universe u v w
variable {E : Structure.{u}} {M : Structure.{u}} {N : Structure.{v}} {D : Structure.{w}}

/-- The two ordered-pair coordinates in the table entry are bounded
by members of that entry, so we need no power set parameter. -/
set_predicate selected_aux / selected0 (H T f g) in M satisfies selected_aux_sat :=
  ⟪∃ p ∈ T, ∃ t ∈ p, ∃ w ∈ t, ∃ D ∈ t, ∃ a ∈ H,
    kpair0_sat_l(p,w,D) ∧ kpair0_sat_l(w,f,g) ∧ a ∈ D⟫

theorem selected_delta {n} (H T f g : Term n) : (selected0 H T f g).IsDelta0 :=
  .existsMem _ (.existsMem _ (.existsMem _ (.existsMem _ (.existsMem _
    (.conj (kpair0_delta_l ..) (.conj (kpair0_delta_l ..) (.mem _ _)))))))

theorem selected_sat (hE : Extensional M) {d} (ρ : Env M d) (H T f g : Term d) :
    Formula.satisfies ρ (selected0 H T f g) ↔
      Fe_selected_d (H.eval ρ) (T.eval ρ) (f.eval ρ) (g.eval ρ) := by
  simp only [selected0, Formula.satisfies_existsMem_iff, Formula.satisfies_mem_iff,
    Formula.satisfies_conj_iff, kpair0_sat_l hE, Definitional.Term.eval_weaken,
    Definitional.Term.eval_newest]
  constructor
  · rintro ⟨p,hp,_,_,w,_,D,_,a,ha,pw,wf,ad⟩
    exact ⟨w,D,a,wf,⟨p,pw,hp⟩,ha,ad⟩
  · rintro ⟨w,D,a,wf,⟨p,pw,hp⟩,ha,ad⟩
    obtain ⟨s,t,_,pt,pp⟩ := pw
    exact ⟨p,hp,t,(pp t).mpr (Or.inr rfl),w,(pt w).mpr (Or.inl rfl),D,
      (pt D).mpr (Or.inr rfl),a,ha,⟨s,t,by assumption,pt,pp⟩,wf,ad⟩

set_predicate chart_aux / chart0 (X H T g A C q U k a) in M satisfies chart_aux_sat :=
  ⟪A ⊆ X ∧ (∀ t ∈ X, t ∈ A ↔ (∃ p ∈ H, fn0_sat_l(p,X,t))) ∧
    fn0_sat_l(A,C,q) ∧ fn0_sat_l(C,U,k) ∧
    (∃ B ∈ C, rd_entry0_sat_l(g,B,q) ∧ rd_entry0_sat_l(B,a,k)) ∧
    (∀ r ∈ A, ∀ B ∈ C, ∀ x ∈ U, rd_entry0_sat_l(r,B,q) → rd_entry0_sat_l(B,x,k) →
      ∀ y ∈ x, ∃ s ∈ A, ∃ D ∈ C, rd_entry0_sat_l(s,D,q) ∧
        rd_entry0_sat_l(D,y,k) ∧ selected_sat(H,T,s,r)) ∧
    (∀ r ∈ A, ∀ B ∈ C, ∀ x ∈ U, ∀ s ∈ A, ∀ D ∈ C, ∀ y ∈ U,
      rd_entry0_sat_l(r,B,q) → rd_entry0_sat_l(B,x,k) → rd_entry0_sat_l(s,D,q) →
        rd_entry0_sat_l(D,y,k) → selected_sat(H,T,s,r) → y ∈ x)⟫

theorem chart_delta {d} (X H T g A C q U k a : Term d) : (chart0 X H T g A C q U k a).IsDelta0 := by
  exact .conj (.atom _ _ _) (.conj
    (.forallMem _ (.iff (.mem _ _) (.existsMem _ (fn0_delta_l ..))))
    (.conj (fn0_delta_l ..) (.conj (fn0_delta_l ..) (.conj
      (.existsMem _ (.conj (rd_entry0_delta_l ..) (rd_entry0_delta_l ..)))
      (.conj
        (.forallMem _ (.forallMem _ (.forallMem _
          (.imp (rd_entry0_delta_l ..) (.imp (rd_entry0_delta_l ..)
          (.forallMem _ (.existsMem _ (.existsMem _
            (.conj (rd_entry0_delta_l ..) (.conj (rd_entry0_delta_l ..)
              (selected_delta ..)))))))))))
        (.forallMem _ (.forallMem _ (.forallMem _ (.forallMem _ (.forallMem _ (.forallMem _
          (.imp (rd_entry0_delta_l ..) (.imp (rd_entry0_delta_l ..)
            (.imp (rd_entry0_delta_l ..) (.imp (rd_entry0_delta_l ..)
              (.imp (selected_delta ..) (.mem _ _)))))))))))))))))

theorem chart_sat (hE : Extensional M) {d} (ρ : Env M d) (X H T g A C q U k a : Term d) :
    Formula.satisfies ρ (chart0 X H T g A C q U k a) ↔
      Chart (X.eval ρ) (H.eval ρ) (T.eval ρ) (g.eval ρ) (A.eval ρ)
        (C.eval ρ) (q.eval ρ) (U.eval ρ) (k.eval ρ) (a.eval ρ) := by
  simp only [chart0, Formula.satisfies_existsMem_iff, Formula.satisfies_mem_iff,
    Formula.satisfies_forallMem_iff, Formula.satisfies_imp_iff, Formula.satisfies_iff_iff,
    Formula.satisfies_conj_iff, Formula.satisfies_subset_iff,
    fn0_sat_l hE, rd_entry0_sat_l hE, selected_sat hE, Definitional.Term.eval_weaken,
    Definitional.Term.eval_newest]
  constructor
  · rintro ⟨sub,allowed,quot,collapse,reads,down,up⟩
    refine ⟨fun t => ⟨fun h => ⟨sub t h,(allowed t (sub t h)).mp h⟩,
      fun ⟨tx,p⟩ => (allowed t tx).mpr p⟩,quot,collapse,reads,?_,?_⟩
    · intro r b x ra bc xu rb bx y yx
      obtain ⟨s,sa,d,dc,sd,dy,sr⟩ := down r ra b bc x xu rb bx y yx
      exact ⟨s,d,sa,dc,sd,dy,sr⟩
    · exact fun r b x s d y ra bc xu sa dc yu => up r ra b bc x xu s sa d dc y yu
  · intro h
    refine ⟨fun t ht => ((h.allowed t).mp ht).1,
      fun t ht => (h.allowed t).trans (and_iff_right ht), h.quotient,h.collapse,h.reads,?_,?_⟩
    · intro r ra b bc x xu rb bx y yx
      obtain ⟨s,d,sa,dc,sd,dy,sr⟩ := h.down r b x ra bc xu rb bx y yx
      exact ⟨s,sa,d,dc,sd,dy,sr⟩
    · exact fun r ra b bc x xu s sa d dc y yu => h.up r b x s d y ra bc xu sa dc yu

noncomputable def chartCode : Formula 1 10 :=
  chart0 (.bound 0) (.bound 1) (.bound 2) (.bound 3) (.bound 4)
    (.bound 5) (.bound 6) (.bound 7) (.bound 8) (.bound 9)

theorem chartCode_delta : chartCode.IsDelta0 := chart_delta ..

theorem chartCode_closed : chartCode.FreeClosed :=
  chart0_freeClosed _ _ _ _ _ _ _ _ _ _ rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl

def chartArgs (E : Structure) (X H T g A C q U k a : E.Domain) : Fin 10 → E.Domain :=
  Fin.cases X (Fin.cases H (Fin.cases T (Fin.cases g (Fin.cases A
    (Fin.cases C (Fin.cases q (Fin.cases U (Fin.cases k (fun _ => a)))))))))

def chartEnv (E : Structure) (v : Fin 10 → E.Domain) : Env E 10 := ⟨v,fun _ => v 0⟩

theorem chartCode_sat (hE : Extensional M) (t : Fin 10 → M.Domain) :
    Formula.satisfies (chartEnv M t) chartCode ↔
      Chart (t 0) (t 1) (t 2) (t 3) (t 4) (t 5) (t 6) (t 7) (t 8) (t 9) :=
  chart_sat hE (chartEnv M t) (.bound 0) (.bound 1) (.bound 2) (.bound 3) (.bound 4)
    (.bound 5) (.bound 6) (.bound 7) (.bound 8) (.bound 9)

theorem chartArg_lift {r : M.Domain → N.Domain → Prop}
    {X H T g A C q U k a : M.Domain} {X' H' T' g' A' C' q' U' k' a' : N.Domain}
    (x0 : r X X') (x1 : r H H') (x2 : r T T') (x3 : r g g') (x4 : r A A')
    (x5 : r C C') (x6 : r q q') (x7 : r U U') (x8 : r k k') (x9 : r a a') :
    ∀ i, r (chartArgs M X H T g A C q U k a i) (chartArgs N X' H' T' g' A' C' q' U' k' a' i) :=
  Fin.cases x0 (Fin.cases x1 (Fin.cases x2 (Fin.cases x3 (Fin.cases x4
    (Fin.cases x5 (Fin.cases x6 (Fin.cases x7 (Fin.cases x8 (fun _ => x9)))))))))

end UltimateL.Prelim

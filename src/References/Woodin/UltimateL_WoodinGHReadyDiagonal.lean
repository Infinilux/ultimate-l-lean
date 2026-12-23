import UltimateL_WoodinGHPrincipalExit
import UltimateL_WoodinGHVoteLowRetract

/-! A literal universal graph of a selected level is not a real set
of that same level. Even a signed reduction to any of its own real
sets is impossible. No replacement, choice, or ZF in the level. -/
namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel InnerModel.Relative Internal Descriptive LargeCardinal FilterZF Pmax
open UltimateL.Sealing UltimateL.Sealing.Measure UltimateL.Intro.Remark44.Bounded UltimateL.Intro.WeakCollapse
open UltimateL.Sealing.Reduction UltimateL.Intro.Wadge
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K

set_predicate GhLiteralDiag / ghLiteralDiag_m (w R f g E q) in M :=
  ⟪¬ ∃ a ∈ R, GhCodePair(w,f,g,q,f,a) ∧ ∃ c ∈ R, GhCodePair(w,f,g,a,q,c) ∧ c ∈ E⟫

theorem ghLiteralDiag_delta {n} (w R f g E q : Term n) :
    (ghLiteralDiag_m w R f g E q).IsDelta0 := by
  have h {k} (a b c d e v : Term k) : (ghCodePair_m a b c d e v).IsDelta0 :=
    .conj (fn0_delta_l ..) (.forallMem _ (.forallMem _ (.forallMem _ (.forallMem _
      (.imp (rd_entry0_delta_l ..) (.imp (rd_entry0_delta_l ..) (.imp (rd_entry0_delta_l ..)
        (.conj (rd_entry0_delta_l ..) (rd_entry0_delta_l ..)))))))))
  exact .neg (.existsMem _ (.conj (h ..) (.existsMem _ (.conj (h ..) (.mem _ _)))))

set_option maxHeartbeats 1400000 in
theorem gh_ready_literal_diagonal {w R f g E P T F B S : M.Domain}
    (real : Baire_d J w R) (idx : Kc_index_d J w f g)
    (wf : Wc_map_d R P T F)
    (read : ∀ a b, Rd_entry_d a b P ↔ M.mem a R ∧ M.mem b R ∧
      ∃ c, GhCodePair w f g a b c ∧ M.mem c E)
    (edge : ∀ a b u v, Rd_entry_d a u F → Rd_entry_d b v F → (Rd_entry_d a b P ↔ M.mem u v))
    (anchors : GhLiteralAnchors (M := M) w R f g F)
    (seed : Seed (M := M) B R S) (st : M.mem S T) (ready : GhReadyAt (M:=M) S T st) :
    ¬ M.mem E T := by
  intro et
  obtain ⟨_,lim,lev,_,_⟩ := gh_ready_limit Z wf.transitive st ready
  have rs : M.mem R S := by
    obtain ⟨p,pr,tc⟩ := seed
    exact tc.1 p tc.2.1 R ((pr R).mpr (.inr rfl))
  have rt := wf.transitive S st R rs
  have ft := wf.transitive R rt f ((real.2 f).mpr (fn0_function_l K idx.fst))
  have gt := wf.transitive R rt g ((real.2 g).mpr (fn0_function_l K idx.snd))
  obtain ⟨_,_,wt,_⟩ := gh_rud_closed_real_core Z real (plain_jensen_limit_rud Z lim lev) rt
  let φ : Delta0UnarySchema 5 := {
    code := closedₛ ghLiteralDiag_m (.bound 1) (.bound 2) (.bound 3) (.bound 4) (.bound 5) .newest
    delta0 := deltaₛ ghLiteralDiag_delta .. }
  let ρ : Env M 5 := ⟨fun i => [w,R,f,g,E].get i,fun _ => w⟩
  obtain ⟨D,dt,d⟩ := plain_jensen_limit_separation Z lim seed.transitive lev rt φ ρ
    (Fin.cases wt (Fin.cases rt (Fin.cases ft (Fin.cases gt (Fin.cases et (fun i => i.elim0))))))
  obtain ⟨q,qr,qd⟩ := wf.onto D dt
  have law : M.mem q D ↔ GhLiteralDiag w R f g E q := by
    rw [d,and_iff_right qr]
    simp only [schema_read,φ,ghLiteralDiag_sat_l Z.1]
    rfl
  have qf := fn0_of_function_l K ((real.2 q).mp qr)
  have no : ¬ M.mem q D := by
    intro hit
    obtain ⟨a,pa⟩ := gh_codePair_exists Z real.1 idx qf idx.fst
    have ar := (real.2 a).mpr (fn0_function_l K pa.1)
    obtain ⟨c,pc⟩ := gh_codePair_exists Z real.1 idx pa.1 qf
    exact law.mp hit ⟨a,ar,pa,c,(real.2 c).mpr (fn0_function_l K pc.1),pc,
      (gh_native_pair_truth Z real idx ar qr pc read).mp
        ((edge a q q D (anchors q a qr pa) qd).mpr hit)⟩
  apply no
  apply law.mpr
  rintro ⟨a,ar,pa,c,_,pc,ce⟩
  exact no ((edge a q q D (anchors q a qr pa) qd).mp
    ((gh_native_pair_truth Z real idx ar qr pc read).mpr ce))

#print axioms gh_ready_literal_diagonal
end UltimateL.Intro.RankMarker

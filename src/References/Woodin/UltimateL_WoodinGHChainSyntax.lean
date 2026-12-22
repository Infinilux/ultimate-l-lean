import UltimateL_WoodinGHRealRowSyntax

/-! Recognize well-foundedness of the raw graph by a single HC
formula. A candidate chain is one real and each failure has two rows. -/
namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel InnerModel.Relative Internal Descriptive LargeCardinal FilterZF Pmax
open UltimateL.Sealing UltimateL.Sealing.Measure
open UltimateL.Intro.Remark44.Bounded
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "J" => kp_pair_l (ZF.modelsKP Z)

set_predicate GhAdjacent / ghAdjacent_m (b a j i c w f g) in M :=
  ⟪i ∈ w ∧ j ∈ w ∧ KP.succ0_sat_l(j,i) ∧
    GhPackedRow(w,f,g,c,i,a) ∧ GhPackedRow(w,f,g,c,j,b)⟫

theorem ghAdjacent_delta {n} (b a j i c w f g : Term n) :
    (ghAdjacent_m b a j i c w f g).IsDelta0 :=
  .conj (.mem _ _) (.conj (.mem _ _) (.conj (KP.succ0_delta_l ..)
    (.conj (ghPackedRow_delta ..) (ghPackedRow_delta ..))))

noncomputable def ghChainHC : Kh_form_m 3 :=
  .neg (.existsE (.conj hc_name_guard (.neg
    (.existsE (.existsE (.existsE (.existsE (.conj
      (Kh_form_m.of_formula_l (ghAdjacent_m (.bound 0) (.bound 1) (.bound 2) (.bound 3) (.bound 4) (.bound 5) (.bound 6) (.bound 7))
        (ghAdjacent_m_freeClosed _ _ _ _ _ _ _ _ rfl rfl rfl rfl rfl rfl rfl rfl))
      (.neg (kh_rename_m hc_name_edge (fun i => [0,1,5,6,7].get i)))))))))))

set_option maxHeartbeats 750000 in
theorem gh_chain_hc_truth (p : GhNameQueryData Z) :
    Kh_truth_d p.E p.HC ghChainHC (fun i => [p.ω,p.f,p.g].get i) ↔
      GhNoRealChain (M := M) p.ω p.f p.g p.R p.P := by
  let v : Fin 3 → M.Domain := fun i => [p.ω,p.f,p.g].get i
  let u (c i j a b : M.Domain) : Fin 8 → M.Domain :=
    Fin.cases b (Fin.cases a (Fin.cases j (Fin.cases i (Fin.cases c v))))
  let ψ : Formula 1 8 := ghAdjacent_m (.bound 0) (.bound 1) (.bound 2) (.bound 3) (.bound 4) (.bound 5) (.bound 6) (.bound 7)
  have cl : ψ.FreeClosed := ghAdjacent_m_freeClosed _ _ _ _ _ _ _ _ rfl rfl rfl rfl rfl rfl rfl rfl
  have guard (c) (ch : p.HC c) :
      Kh_truth_d p.E p.HC hc_name_guard (Fin.cases c v) ↔ M.mem c p.R := by
    have eq : Fin.cases c v = fun i => [c,p.ω,p.f,p.g].get i := funext (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (fun i => i.elim0)))))
    refine (Iff.of_eq (congrArg (Kh_truth_d p.E p.HC hc_name_guard) eq)).trans ?_
    exact hc_name_guard_truth Z p.trans p.real p.wH p.fH p.gH c ch
  have step (c i j a b) (ch : p.HC c) (ih : p.HC i) (jh : p.HC j)
      (ah : p.HC a) (bh : p.HC b) :
      Kh_truth_d p.E p.HC (Kh_form_m.of_formula_l ψ cl) (u c i j a b) ↔
        GhAdjacent b a j i c p.ω p.f p.g := by
    have own : ∀ k, p.HC (u c i j a b k) := Fin.cases bh (Fin.cases ah (Fin.cases jh
      (Fin.cases ih (Fin.cases ch (Fin.cases p.wH (Fin.cases p.fH (Fin.cases p.gH (fun k => k.elim0))))))))
    exact (kh_delta0_truth_l Z.1 p.E p.trans ψ cl (ghAdjacent_delta ..) _ own p.wH).trans
      (ghAdjacent_sat_l Z.1 ⟨u c i j a b,fun _ => p.ω⟩ (.bound 0) (.bound 1) (.bound 2) (.bound 3) (.bound 4) (.bound 5) (.bound 6) (.bound 7))
  have edge (c i j a b) (ar : M.mem a p.R) (br : M.mem b p.R) :
      Kh_truth_d p.E p.HC (kh_rename_m hc_name_edge (fun i => [0,1,5,6,7].get i)) (u c i j a b) ↔
        Rd_entry_d b a p.P := by
    have eq : (u c i j a b) ∘ (fun k : Fin 5 => [0,1,5,6,7].get k) =
        fun k => [b,a,p.ω,p.f,p.g].get k := funext (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (fun i => i.elim0))))))
    rw [kh_rename_truth_l,eq]
    exact hc_name_edge_truth Z p.trans p.real p.cover p.wH p.fH p.gH p.read _ _ br ar
  constructor
  · intro h c cr desc
    have ch := p.cover _ cr
    apply h
    refine ⟨c,ch,(guard c ch).mpr cr,?_⟩
    rintro ⟨i,ih,j,jh,a,ah,b,bh,pair,fail⟩
    obtain ⟨iw,jw,s,ra,rb⟩ := (step c i j a b ch ih jh ah bh).mp pair
    have ar := (p.real.2 a).mpr (fn0_function_l (ZF.modelsKP Z) ra.1)
    have br := (p.real.2 b).mpr (fn0_function_l (ZF.modelsKP Z) rb.1)
    exact fail ((edge c i j a b ar br).mpr (desc i j a b iw jw ar br s ra rb))
  · intro no
    rintro ⟨c,ch,pass,miss⟩
    apply no c ((guard c ch).mp pass)
    intro i j a b iw jw ar br s ra rb
    have ih := p.trans _ p.wH _ iw
    have jh := p.trans _ p.wH _ jw
    have ah := p.cover _ ar
    have bh := p.cover _ br
    apply Classical.byContradiction
    intro absent
    exact miss ⟨i,ih,j,jh,a,ah,b,bh,(step c i j a b ch ih jh ah bh).mpr ⟨iw,jw,s,ra,rb⟩,
      fun hit => absent ((edge c i j a b ar br).mp hit)⟩

attribute [irreducible] ghChainHC
#print axioms gh_chain_hc_truth
end UltimateL.Intro.RankMarker

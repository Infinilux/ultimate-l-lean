import ColumnReadyBoundedRelativeOb
namespace UltimateL.RouteCol
open YesMetaZFC.SetTheory Definitional.Project InnerModel InnerModel.Relative Descriptive Internal Pmax LargeCardinal FilterZF
open UltimateL.Sealing UltimateL.Intro UltimateL.Intro.RankMarker UltimateL.Intro.Remark44.Bounded UltimateL.Intro.WeakCollapse
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "I" => kp_pair_l K
local_alias "K₁" => ZF.models_kpi_l Z
set_option maxHeartbeats 1500000
attribute [local irreducible] vp_ob_base_m vp_ob_body_m vp_ob_test_m

/-- Use separate parentheses for the two height inclusions. -/
set_predicate VpCellOrd / vp_cell_ord_m (B b) in M satisfies vp_cell_ord_read :=
  ⟪KP.ord0_sat_l(b)∧(∀i∈b,i∈B)∧(∀i∈B,KP.ord0_sat_l(i)→i∈b)⟫
theorem vp_cell_ord_delta {n} (B b : Term n) : (vp_cell_ord_m B b).IsDelta0 :=
  .conj (KP.ord0_delta_l _) (.conj (.forallMem _ (.mem ..))
    (.forallMem _ (.imp (KP.ord0_delta_l _) (.mem ..))))

noncomputable def vp_ob_cell_m {n} (V S p a B b q : Term n) : Formula 1 n :=
  .conj (.mem B V) (.conj (.mem b V) (.conj (.mem q V) (.conj (.mem S B)
    (.conj (vp_cell_ord_m B b)
      (.conj (vp_ob_in_m B q p a)
        (lr_rel_m (ghReady_m (.newest : Term 1)) B (fun _=>S)))))))

theorem vp_ob_cell_delta {n} (V S p a B b q : Term n) : (vp_ob_cell_m V S p a B b q).IsDelta0 :=
  .conj (.mem ..) (.conj (.mem ..) (.conj (.mem ..) (.conj (.mem ..)
    (.conj (vp_cell_ord_delta ..) (.conj (vp_ob_in_delta ..) (lr_rel_delta_l ..))))))

theorem vp_ob_cell_closed {n} (V S p a B b q : Term n)
    (vc:V.freeSupport=[]) (sc:S.freeSupport=[]) (pc:p.freeSupport=[]) (ac:a.freeSupport=[])
    (bc:B.freeSupport=[]) (btc:b.freeSupport=[]) (qc:q.freeSupport=[]) :
    (vp_ob_cell_m V S p a B b q).FreeClosed := by
  exact ⟨⟨bc,vc⟩,⟨btc,vc⟩,⟨qc,vc⟩,⟨sc,bc⟩,
    vp_cell_ord_m_freeClosed _ _ bc btc,vp_ob_in_closed _ _ _ _ bc qc pc ac,
    lr_rel_closed_l (ghReady_m (.newest : Term 1)) (ghReady_m_freeClosed _ rfl) B (fun _=>S) bc (fun _=>sc)⟩

def VpObCell (V S p a B b q : M.Domain) : Prop :=
  M.mem B V∧M.mem b V∧M.mem q V∧M.TransitiveSet B∧
    Ja_d S b B∧(∀c,M.mem c b↔M.mem c B∧M.IsOrdinal c)∧
    (∃ sb : M.mem S B,GhReadyAt (M:=M) S B sb)∧VpObIn B q p a

include Z in
theorem vp_ob_cell_sat {n} (ρ : Env M n) (V S p a B b q : Term n) :
    Formula.satisfies ρ (vp_ob_cell_m V S p a B b q) ↔
      VpObCell (V.eval ρ) (S.eval ρ) (p.eval ρ) (a.eval ρ) (B.eval ρ) (b.eval ρ) (q.eval ρ) := by
  let V' := V.eval ρ
  let S' := S.eval ρ
  let p' := p.eval ρ
  let a' := a.eval ρ
  let B' := B.eval ρ
  let b' := b.eval ρ
  let q' := q.eval ρ
  have obeq : Formula.satisfies ρ (vp_ob_in_m B q p a)↔VpObIn B' q' p' a' :=
    (vp_ob_in_sat ρ B q p a).trans vp_ob_in_iff.symm
  have hteq : Formula.satisfies ρ (vp_cell_ord_m B b) ↔
      M.IsOrdinal b'∧M.MemberSubset b' B'∧∀i,M.mem i B'→M.IsOrdinal i→M.mem i b' := by
    rw [vp_cell_ord_read K]
    rfl
  have rd (bt : M.TransitiveSet B') (sb : M.mem S' B') :
      Formula.satisfies ρ (lr_rel_m (ghReady_m (.newest : Term 1)) B (fun _=>S))↔
      GhReadyAt (M:=M) S' B' sb := by
    let η : Env (rt_model_l B' ⟨⟨S',sb⟩⟩) 1 := ⟨fun _=>⟨S',sb⟩,fun _=>⟨S',sb⟩⟩
    exact (sc_relative_sat_l bt _ (ghReady_m (.newest : Term 1)) (ghReady_m_freeClosed _ rfl)
      η ρ B (fun _=>S) rfl (fun _=>rfl)).trans (ghReady_sat_l (rt_model_ext_l Z.1 bt _) η .newest)
  simp only [vp_ob_cell_m,Formula.satisfies_conj_iff,Formula.satisfies_mem_iff]
  rw [hteq,obeq]
  constructor
  · rintro ⟨bv,hv,qv,sb,⟨ord,sub,high⟩,ob,ht⟩
    have bt := (vp_ob_in_iff.mp ob).1
    have ready := (rd bt sb).mp ht
    obtain ⟨c,_,lev,height,_⟩ := gh_ready_limit Z bt sb ready
    have eq : c=b' := Z.1.eq_of_same_members _ _ fun i=>by
      rw [height];exact ⟨fun ⟨ib,io⟩=>high i ib io,fun ib=>⟨sub i ib,ord.mem ib⟩⟩
    have j : Ja_d S' b' B' := eq ▸ lev
    have ht' : ∀i,M.mem i b'↔M.mem i B'∧M.IsOrdinal i := eq ▸ height
    exact ⟨bv,hv,qv,bt,j,ht',⟨sb,ready⟩,ob⟩
  · rintro ⟨bv,hv,qv,bt,lev,height,⟨sb,ready⟩,ob⟩
    exact ⟨bv,hv,qv,sb,⟨lev.1,fun i ib=>((height i).mp ib).1,
      fun i ib io=>(height i).mpr ⟨ib,io⟩⟩,ob,(rd bt sb).mpr ready⟩

include Z in
theorem vp_ob_cell_unique {V S p a a' B B' b q : M.Domain}
    (h : VpObCell V S p a B b q) (h' : VpObCell V S p a' B' b q) : a=a' := by
  obtain ⟨_,_,_,_,j,_,_,ob⟩ := h
  obtain ⟨_,_,_,_,k,_,_,ob'⟩ := h'
  obtain rfl := ja_value_unique_l S K₁ j.2 k.2
  exact vp_ob_in_unique Z ob ob'

#print axioms vp_ob_cell_sat
#print axioms vp_ob_cell_unique
end UltimateL.RouteCol


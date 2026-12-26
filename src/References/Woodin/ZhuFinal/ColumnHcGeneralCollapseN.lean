import ColumnHcGeneralTruthN
import YesMetaZFC.SetTheory.Card.OrdinalImage
namespace UltimateL.RouteCol
open YesMetaZFC.SetTheory Definitional.Project InnerModel InnerModel.Relative Descriptive Internal Pmax LargeCardinal FilterZF
open YesMetaZFC.Model.Forcing.Internal UltimateL.Sealing UltimateL.Intro UltimateL.Intro.RankMarker UltimateL.Intro.Remark44.Bounded
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "I" => kp_pair_l K

theorem vp_general_ranked_collapseN {w κ D R ρ T G D₀ R₀ a : M.Domain}
    (hw : M.IsOmega w) (dw : M.MemberSubset D w) (oκ : M.IsOrdinal κ)
    (rf : Fn0_d w κ ρ)
    (rank : ∀i j u v,M.mem i w→M.mem j w→Rd_entry_d i j R→
      Rd_entry_d i u ρ→Rd_entry_d j v ρ→M.mem u v)
    (gt : M.IsSetInjectionFromTo I G T w) (tt : M.TransitiveSet T)
    (d₀ : ∀i,M.mem i D₀↔∃t,Rd_entry_d t i G)
    (edge₀ : ∀i j,Rd_entry_d i j R₀↔∃u v,Rd_entry_d u i G∧Rd_entry_d v j G∧M.mem u v)
    (sub : M.MemberSubset D₀ D)
    (edges : ∀i j,M.mem i w→M.mem j D₀→(Rd_entry_d i j R↔Rd_entry_d i j R₀))
    (wa : Rd_entry_d w a G) {n:Nat} {labels vals:Fin n→M.Domain}
    (named:∀i,Rd_entry_d (vals i) (labels i) G)
    {φ:Formula 1 n} (cl:φ.FreeClosed)
    (truth:Rr_denote_d I D R φ labels)
    (cg : ∀ a b,M.mem a D→M.mem b D→(∀t,M.mem t D→(Rd_entry_d t a R↔Rd_entry_d t b R))→
      ∀p,M.mem p D→Rd_entry_d a p R→Rd_entry_d b p R) :
    ∃B,M.TransitiveSet B∧HCActual (M:=M) w B∧M.MemberSubset T B∧
      ∃(wb:M.mem w B) (vb:∀i,M.mem (vals i) B),
        Formula.satisfies (⟨fun i=>⟨vals i,vb i⟩,fun _=>⟨w,wb⟩⟩ :
          Env (rt_model_l B ⟨⟨w,wb⟩⟩) n) φ := by
  obtain ⟨B,F,h⟩ := wc_map_exists_l Z (vp_numeric_relation_wf Z dw rf oκ rank)
  have chart s i (si : Rd_entry_d s i G) : M.mem i D := sub i ((d₀ i).mpr ⟨s,si⟩)
  have pred s i (si : Rd_entry_d s i G) j (jd : M.mem j D) :
      Rd_entry_d j i R↔∃t,M.mem t s∧Rd_entry_d t j G := by
    refine ((edges j i (dw j jd) ((d₀ i).mpr ⟨s,si⟩)).trans (edge₀ j i)).trans ⟨?_,?_⟩
    · rintro ⟨u,v,uj,vi,uv⟩
      exact ⟨u,(gt.2 v s i vi si) ▸ uv,uj⟩
    · rintro ⟨t,ts,tj⟩
      exact ⟨t,s,tj,si,ts⟩
  have full s i t (si : Rd_entry_d s i G) (ts : M.mem t s) : ∃j,Rd_entry_d t j G :=
    (gt.1.2.1 t).mp (tt s (gt.1.input_mem_of_pairMember si) t ts)
  have fixed s i (si : Rd_entry_d s i G) : Rd_entry_d i s F := by
    obtain ⟨y,_,iy⟩ := h.function.2.1 i (chart s i si)
    exact (collapsed_anchor Z (T:=T) h chart pred full si iy) ▸ iy
  have tb : M.MemberSubset T B := by
    intro s st
    obtain ⟨i,si⟩ := (gt.1.2.1 s).mp st
    exact (h.function.bound_l (fixed s i si)).2
  have aw := fixed w a wa
  have bx i := fixed (vals i) (labels i) (named i)
  have yes := (vp_general_map_truthN Z h cg aw bx cl).mp truth
  have count := ZF.ordinal_image_bound_l I Z (hw.isOrdinal K) (ZF.exists_inclusionInjection Z I dw)
    (fn0_function_l K h.function) h.onto
  obtain ⟨C,c⟩ := KP.exists_insert K B B
  have ct : M.TransitiveSet C := by
    intro z zc a az
    exact (c a).mpr (.inl (((c z).mp zc).elim (fun zb=>h.transitive z zb a az) (fun eq=>eq ▸ az)))
  obtain ⟨q,qf⟩ := ZF.countable_insert_l I Z hw count c
  exact ⟨B,h.transitive,⟨C,q,ct,(c B).mpr (.inr rfl),fn0_of_function_l K qf.1,
    fun a _ b _ i _ ai bi=>qf.2 a b i ai bi⟩,tb,(h.function.bound_l aw).2,fun i=>(h.function.bound_l (bx i)).2,yes⟩


#print axioms vp_general_ranked_collapseN
end UltimateL.RouteCol


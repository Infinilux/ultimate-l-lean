import ColumnPresentedTClosure
import ColumnPresentedSmallReadyExistence
namespace UltimateL.RouteCol
open YesMetaZFC.SetTheory Definitional.Project InnerModel InnerModel.Relative Descriptive Internal Pmax LargeCardinal FilterZF Ideal
open UltimateL.Sealing UltimateL.Intro UltimateL.Intro.RankMarker UltimateL.Intro.Remark44.Bounded UltimateL.Intro.WeakCollapse
open UltimateL.HODSeat.RelativeDegree UltimateL.Intro.Wadge UltimateL.RouteUniform
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "I" => kp_pair_l K
def vpPairGraph : VpSmall 3 2 := (VpSmall.allO (VpSmall.imp (.bit 0 0 0) (VpSmall.iff (.bit 1 0 1) (VpSmall.or (.eq 0 2) (.eq 0 3)))))
noncomputable def vpReadyGraph : VpSmall 1 2 :=
  VpSmall.graphKh (Kh_form_m.of_formula_l (ghReady_m (.newest : Term 1)) (ghReady_m_freeClosed _ rfl))

include Z in
theorem vp_pair_graph_exact {η X D E B L C F p i j q a b : M.Domain}
    (model : VpDiagram (M:=M) η D E B L C F) (pq : Rd_entry_d p q F)
    (ia : Rd_entry_d i a F) (jb : Rd_entry_d j b F) :
    vpPairGraph.nativeTruth η X (fun k=>[p,i,j].get k) (fun k=>[D,E].get k)↔Pair_d M q a b := by
  obtain ⟨field,edge,iso⟩ := model
  have ff := fn0_function_l K iso.function
  have eh {s t u v} (su : Rd_entry_d s u F) (tv : Rd_entry_d t v F) :
      Rd_entry_d s t E↔M.mem u v := by
    have sb := ff.input_mem_of_pairMember su
    have tb := ff.input_mem_of_pairMember tv
    exact (show Rd_entry_d s t E↔Rd_entry_d s t L from ⟨fun h=>(edge _ _).mpr ⟨sb,tb,h⟩,fun h=>((edge _ _).mp h).2.2⟩).trans
      (iso.member _ sb _ tb _ (ff.output_mem_of_pairMember su) _ (ff.output_mem_of_pairMember tv) su tv)
  simp only [vpPairGraph,VpSmall.nativeTruth,vpAllO_read,vpIff_read,vpImp_read,vpOr_read]
  change (∀s,M.mem s η→Rd_entry_d s s D→(Rd_entry_d s p E↔s=i∨s=j))↔_
  constructor
  · intro h u
    constructor
    · intro uq
      obtain ⟨s,sb,su⟩ := iso.onto u (iso.transitive q (ff.output_mem_of_pairMember pq) u uq)
      obtain ⟨sh,sd⟩ := (field s).mp sb
      rcases (h s sh sd).mp ((eh su pq).mpr uq) with rfl|rfl
      · exact .inl (ff.1.2 _ _ _ su ia)
      · exact .inr (ff.1.2 _ _ _ su jb)
    · rintro (rfl|rfl)
      · obtain ⟨ih,id⟩ := (field i).mp (ff.input_mem_of_pairMember ia)
        exact (eh ia pq).mp ((h i ih id).mpr (.inl rfl))
      · obtain ⟨jh,jd⟩ := (field j).mp (ff.input_mem_of_pairMember jb)
        exact (eh jb pq).mp ((h j jh jd).mpr (.inr rfl))
  · intro h s sh sd
    obtain ⟨u,uc,su⟩ := ff.2.2 s ((field s).mpr ⟨sh,sd⟩)
    rw [eh su pq,h u]
    constructor
    · rintro (rfl|rfl)
      · exact .inl (iso.injective _ ((field s).mpr ⟨sh,sd⟩) _ (ff.input_mem_of_pairMember ia) _ uc su ia)
      · exact .inr (iso.injective _ ((field s).mpr ⟨sh,sd⟩) _ (ff.input_mem_of_pairMember jb) _ uc su jb)
    · rintro (rfl|rfl)
      · exact .inl (ff.1.2 _ _ _ su ia)
      · exact .inr (ff.1.2 _ _ _ su jb)

theorem vp_graph_ready_exact {η X D E B L C F s S z : M.Domain}
    (model : VpDiagram (M:=M) η D E B L C F) (empty : ∀u,¬M.mem u z)
    (sS : Rd_entry_d s S F) :
    vpReadyGraph.nativeTruth η X (fun _=>s) (fun i=>[D,E].get i)↔
      GhReadyAt (M:=M) S C ((fn0_function_l K model.2.2.function).output_mem_of_pairMember sS) := by
  have sc := (fn0_function_l K model.2.2.function).output_mem_of_pairMember sS
  let iso := model.2.2
  have isoE : Wc_iso_d B E C F := ⟨iso.transitive,iso.function,iso.onto,iso.injective,
    fun i ib j jb x xc y yc ix jy=>(show Rd_entry_d i j E↔Rd_entry_d i j L from
      ⟨fun h=>(model.2.1 _ _).mpr ⟨ib,jb,h⟩,fun h=>((model.2.1 _ _).mp h).2.2⟩).trans
      (iso.member _ ib _ jb _ xc _ yc ix jy)⟩
  exact (vp_graph_formula_read Z (X:=X) (fun i h=>((model.1 i).mp h).1) model.1 isoE empty sc
    (ghReady_m (.newest : Term 1)) (ghReady_m_freeClosed _ rfl) (fun _=>s) (fun _=>S) (fun _=>sS)).trans
    (ghReady_sat_l (rt_model_ext_l Z.1 model.2.2.transitive _) _ .newest)

/- Seed of a pair, not just an arbitrary transitive extension containing
the parameters. -/
def vpSeedGraph : VpSmall 3 2 :=
  .exO (.and (.bit 0 0 0) (.and
    (vpPairGraph.rename (fun i=>[(0 : Fin 4),1,2].get i) id)
    (vpTC.rename (fun i=>[(3 : Fin 4),0].get i) id)))

theorem vp_seed_graph_exact {η P X D E B L C F i j s a y S : M.Domain}
    (prod : M.IsCartesianProduct I P η η) (pow : M.IsPowerSetOf X P)
    (model : VpDiagram η D E B L C F)
    (ia : Rd_entry_d i a F) (jy : Rd_entry_d j y F) (sS : Rd_entry_d s S F) :
    vpSeedGraph.nativeTruth η X (fun k=>[i,j,s].get k) (fun k=>[D,E].get k)↔Seed (M:=M) a y S := by
  change (∃p,M.mem p η∧Rd_entry_d p p D∧
    (vpPairGraph.rename _ _).nativeTruth η X (Fin.cases p (fun k=>[i,j,s].get k)) (fun k=>[D,E].get k)∧
    (vpTC.rename _ _).nativeTruth η X (Fin.cases p (fun k=>[i,j,s].get k)) (fun k=>[D,E].get k))↔_
  have ff := fn0_function_l K model.2.2.function
  constructor
  · rintro ⟨p,ph,pd,hp,ht⟩
    obtain ⟨q,qC,pq⟩ := ff.2.2 p ((model.1 p).mpr ⟨ph,pd⟩)
    rw [vp_small_rename_native] at hp ht
    have pairEq : (Fin.cases p (fun k=>[i,j,s].get k))∘(fun k=>[(0 : Fin 4),1,2].get k)=(fun k=>[p,i,j].get k) :=
      funext (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (fun k=>k.elim0))))
    have tcEq : (Fin.cases p (fun k=>[i,j,s].get k))∘(fun k=>[(3 : Fin 4),0].get k)=(fun k=>[s,p].get k) :=
      funext (Fin.cases rfl (Fin.cases rfl (fun k=>k.elim0)))
    exact ⟨q,(vp_pair_graph_exact Z (X:=X) model pq ia jy).mp (pairEq ▸ hp),
      (vp_tc_exact Z prod pow model sS pq).mp (tcEq ▸ ht)⟩
  · rintro ⟨q,pair,tc⟩
    obtain ⟨p,pb,pq⟩ := model.2.2.onto q (model.2.2.transitive _ (ff.output_mem_of_pairMember sS) _ tc.2.1)
    obtain ⟨ph,pd⟩ := (model.1 p).mp pb
    refine ⟨p,ph,pd,?_,?_⟩
    · rw [vp_small_rename_native]
      exact (vp_pair_graph_exact Z (X:=X) model pq ia jy).mpr pair
    · rw [vp_small_rename_native]
      exact (vp_tc_exact Z prod pow model sS pq).mpr tc

#print axioms vp_pair_graph_exact
#print axioms vp_graph_ready_exact
#print axioms vp_seed_graph_exact
end UltimateL.RouteCol

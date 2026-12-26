import ColumnPresentedSeedGraph
import ColumnReadyBoundedRelativeMember
namespace UltimateL.RouteCol
open YesMetaZFC.SetTheory Definitional.Project InnerModel InnerModel.Relative Descriptive Internal Pmax LargeCardinal FilterZF Ideal
open UltimateL.Sealing UltimateL.Intro UltimateL.Intro.RankMarker UltimateL.Intro.Remark44.Bounded UltimateL.Intro.WeakCollapse
open UltimateL.HODSeat.RelativeDegree UltimateL.Intro.Wadge UltimateL.RouteUniform
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "I" => kp_pair_l K

theorem vp_diagram_small {η D E B L C F : M.Domain} (d : VpDiagram η D E B L C F) :
    M.CardinalLessOrEqual I C η := by
  obtain ⟨field,edge,iso⟩ := d
  have ff := fn0_function_l K iso.function
  have bij : M.IsSetBijectionFromTo I F B C :=
    ⟨⟨ff,fun i j x ix jx=>iso.injective _ (ff.input_mem_of_pairMember ix) _
      (ff.input_mem_of_pairMember jx) _ (ff.output_mem_of_pairMember ix) ix jx⟩,iso.onto⟩
  obtain ⟨H,hi,_⟩ := ZF.exists_inverseBijection Z I bij
  obtain ⟨G,gi⟩ := ZF.exists_inclusionInjection Z I (fun q qb=>((field q).mp qb).1)
  exact ZF.exists_compositionInjection Z I hi gi

noncomputable def vpConstructibleCell : VpSmall 7 8 :=
  .and (vpValidGraph.rename Fin.elim0 (fun i=>[(0 : Fin 8),1].get i))
    (.and (.bit 0 0 0) (.and (.bit 0 1 1) (.and (.bit 0 2 2) (.and (.bit 0 3 3)
      (.and (vpBisim.rename (fun i=>[(4 : Fin 7),3].get i) (fun i=>[(2 : Fin 8),3,0,1].get i))
      (.and (vpBisim.rename (fun i=>[(5 : Fin 7),2].get i) (fun i=>[(4 : Fin 8),5,0,1].get i))
      (.and (vpBisim.rename (fun i=>[(6 : Fin 7),1].get i) (fun i=>[(6 : Fin 8),7,0,1].get i))
      (.and (vpSeedGraph.rename (fun i=>[(3 : Fin 7),2,0].get i) (fun i=>[(0 : Fin 8),1].get i))
        (vpReadyGraph.rename (fun _=>0) (fun i=>[(0 : Fin 8),1].get i))))))))))

noncomputable def vpConstructibleGraph : VpSmall 3 6 :=
  .exR (.exR (.exO (.exO (.exO (.exO vpConstructibleCell)))))

def VpConstructibleRaw (η X D₀ E₀ D₁ E₁ D₂ E₂ i j k : M.Domain) : Prop :=
    ∃ E,M.mem E X∧∃D,M.mem D X∧∃ b,M.mem b η∧∃v,M.mem v η∧∃u,M.mem u η∧∃s,M.mem s η∧
      vpValidGraph.nativeTruth η X Fin.elim0 (fun t=>[D,E].get t)∧
      Rd_entry_d s s D∧Rd_entry_d u u D∧Rd_entry_d v v D∧Rd_entry_d b b D∧
      vpBisim.nativeTruth η X (fun t=>[i,b].get t) (fun t=>[D₀,E₀,D,E].get t)∧
      vpBisim.nativeTruth η X (fun t=>[j,v].get t) (fun t=>[D₁,E₁,D,E].get t)∧
      vpBisim.nativeTruth η X (fun t=>[k,u].get t) (fun t=>[D₂,E₂,D,E].get t)∧
      vpSeedGraph.nativeTruth η X (fun t=>[b,v,s].get t) (fun t=>[D,E].get t)∧
      vpReadyGraph.nativeTruth η X (fun _=>s) (fun t=>[D,E].get t)

attribute [local irreducible] vpReadyGraph vpSeedGraph vpBisim vpValidGraph
set_option maxRecDepth 8192 in
set_option maxHeartbeats 1200000 in
theorem vp_constructible_raw_read {η X D₀ E₀ D₁ E₁ D₂ E₂ i j k : M.Domain} :
    vpConstructibleGraph.nativeTruth η X (fun t=>[i,j,k].get t) (fun t=>[D₀,E₀,D₁,E₁,D₂,E₂].get t)↔
      VpConstructibleRaw η X D₀ E₀ D₁ E₁ D₂ E₂ i j k := by
  unfold VpConstructibleRaw
  simp only [vpConstructibleGraph,vpConstructibleCell,VpSmall.nativeTruth,vp_small_rename_native]
  refine exists_congr fun E=>and_congr_right fun eX=>exists_congr fun D=>and_congr_right fun dX=>
    exists_congr fun b=>and_congr_right fun bh=>exists_congr fun v=>and_congr_right fun vh=>
    exists_congr fun u=>and_congr_right fun uh=>exists_congr fun s=>and_congr_right fun sh=>?_
  let A : Fin 7→M.Domain := Fin.cases s (Fin.cases u (Fin.cases v (Fin.cases b (fun t=>[i,j,k].get t))))
  let Q : Fin 8→M.Domain := Fin.cases D (Fin.cases E (fun t=>[D₀,E₀,D₁,E₁,D₂,E₂].get t))
  have aa0 : A∘Fin.elim0=Fin.elim0 := funext fun i=>i.elim0
  have ar0 : A∘(fun i=>[(4 : Fin 7),3].get i)=(fun t=>[i,b].get t) := by
    -- different binder name for the outer fixed root
    exact funext (Fin.cases rfl (Fin.cases rfl (fun t=>t.elim0)))
  have ar1 : A∘(fun i=>[(5 : Fin 7),2].get i)=(fun t=>[j,v].get t) :=
    funext (Fin.cases rfl (Fin.cases rfl (fun t=>t.elim0)))
  have ar2 : A∘(fun i=>[(6 : Fin 7),1].get i)=(fun t=>[k,u].get t) :=
    funext (Fin.cases rfl (Fin.cases rfl (fun t=>t.elim0)))
  have ars : A∘(fun i=>[(3 : Fin 7),2,0].get i)=(fun t=>[b,v,s].get t) :=
    funext (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (fun t=>t.elim0))))
  have arR : A∘(fun _ : Fin 1=> (0 : Fin 7))=(fun _=>s) :=
    funext (Fin.cases rfl (fun t=>t.elim0))
  have qr : Q∘(fun i=>[(0 : Fin 8),1].get i)=(fun t=>[D,E].get t) :=
    funext (Fin.cases rfl (Fin.cases rfl (fun t=>t.elim0)))
  have qr0 : Q∘(fun i=>[(2 : Fin 8),3,0,1].get i)=(fun t=>[D₀,E₀,D,E].get t) :=
    funext (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (fun t=>t.elim0)))))
  have qr1 : Q∘(fun i=>[(4 : Fin 8),5,0,1].get i)=(fun t=>[D₁,E₁,D,E].get t) :=
    funext (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (fun t=>t.elim0)))))
  have qr2 : Q∘(fun i=>[(6 : Fin 8),7,0,1].get i)=(fun t=>[D₂,E₂,D,E].get t) :=
    funext (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (fun t=>t.elim0)))))
  change (vpValidGraph.nativeTruth η X (A∘Fin.elim0) (Q∘(fun i=>[(0 : Fin 8),1].get i))∧
    Rd_entry_d s s D∧Rd_entry_d u u D∧Rd_entry_d v v D∧Rd_entry_d b b D∧
    vpBisim.nativeTruth η X (A∘(fun i=>[(4 : Fin 7),3].get i)) (Q∘(fun i=>[(2 : Fin 8),3,0,1].get i))∧
    vpBisim.nativeTruth η X (A∘(fun i=>[(5 : Fin 7),2].get i)) (Q∘(fun i=>[(4 : Fin 8),5,0,1].get i))∧
    vpBisim.nativeTruth η X (A∘(fun i=>[(6 : Fin 7),1].get i)) (Q∘(fun i=>[(6 : Fin 8),7,0,1].get i))∧
    vpSeedGraph.nativeTruth η X (A∘(fun i=>[(3 : Fin 7),2,0].get i)) (Q∘(fun i=>[(0 : Fin 8),1].get i))∧
    vpReadyGraph.nativeTruth η X (A∘(fun _=>0)) (Q∘(fun i=>[(0 : Fin 8),1].get i)))↔_
  have sub {n m} (φ : VpSmall n m) {a a' : Fin n→M.Domain} {b b' : Fin m→M.Domain}
      (ae : a=a') (be : b=b') : φ.nativeTruth η X a b↔φ.nativeTruth η X a' b' := by
    subst a';subst b';rfl
  exact and_congr (sub vpValidGraph aa0 qr) (and_congr Iff.rfl (and_congr Iff.rfl
    (and_congr Iff.rfl (and_congr Iff.rfl (and_congr (sub vpBisim ar0 qr0)
    (and_congr (sub vpBisim ar1 qr1) (and_congr (sub vpBisim ar2 qr2)
    (and_congr (sub vpSeedGraph ars qr) (sub vpReadyGraph arR qr)))))))))

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2800000 in
theorem vp_constructible_graph_exact {η P X D₀ E₀ B₀ L₀ C₀ F₀ D₁ E₁ B₁ L₁ C₁ F₁ D₂ E₂ B₂ L₂ C₂ F₂ i j k p y a z : M.Domain}
    (prod : M.IsCartesianProduct I P η η) (pow : M.IsPowerSetOf X P)
    (mod₀ : VpDiagram η D₀ E₀ B₀ L₀ C₀ F₀) (mod₁ : VpDiagram η D₁ E₁ B₁ L₁ C₁ F₁)
    (mod₂ : VpDiagram η D₂ E₂ B₂ L₂ C₂ F₂)
    (ip : Rd_entry_d i p F₀) (jy : Rd_entry_d j y F₁) (ka : Rd_entry_d k a F₂)
    (empty : ∀u,¬M.mem u z) :
    vpConstructibleGraph.nativeTruth η X (fun t=>[i,j,k].get t) (fun t=>[D₀,E₀,D₁,E₁,D₂,E₂].get t)↔
      ∃ B S,M.CardinalLessOrEqual I B η∧M.TransitiveSet B∧M.mem a B∧
        ∃ sb : M.mem S B,Seed (M:=M) p y S∧GhReadyAt (M:=M) S B sb := by
  rw [vp_constructible_raw_read]
  constructor
  · rintro ⟨E,eX,D,dX,b,bh,v,vh,u,uh,s,sh,ok,sd,ud,vd,bd,match₀,match₁,match₂,seed,ready⟩
    obtain ⟨B,L,C,F,model⟩ := (vp_valid_graph_iff Z prod pow).mp ok
    have ff := fn0_function_l K model.2.2.function
    obtain ⟨S,sC,sS⟩ := ff.2.2 s ((model.1 s).mpr ⟨sh,sd⟩)
    obtain ⟨a',aC,ua⟩ := ff.2.2 u ((model.1 u).mpr ⟨uh,ud⟩)
    obtain ⟨y',yC,vy⟩ := ff.2.2 v ((model.1 v).mpr ⟨vh,vd⟩)
    obtain ⟨p',pC,bp⟩ := ff.2.2 b ((model.1 b).mpr ⟨bh,bd⟩)
    obtain rfl : p=p' := (vp_bisim_root_iff Z prod pow mod₀.1 model.1 mod₀.2.1 model.2.1 mod₀.2.2 model.2.2 ip bp).mp match₀
    obtain rfl : y=y' := (vp_bisim_root_iff Z prod pow mod₁.1 model.1 mod₁.2.1 model.2.1 mod₁.2.2 model.2.2 jy vy).mp match₁
    obtain rfl : a=a' := (vp_bisim_root_iff Z prod pow mod₂.1 model.1 mod₂.2.1 model.2.1 mod₂.2.2 model.2.2 ka ua).mp match₂
    exact ⟨C,S,vp_diagram_small Z model,model.2.2.transitive,aC,sC,
      (vp_seed_graph_exact Z prod pow model bp vy sS).mp seed,(vp_graph_ready_exact Z (X:=X) model empty sS).mp ready⟩
  · rintro ⟨C,S,small,ct,ac,sC,seed,ready⟩
    obtain ⟨D,E,B,L,F,dX,eX,model⟩ := vp_diagram_exists Z prod pow ct small
    have ff := fn0_function_l K model.2.2.function
    have pc : M.mem p C := by
      obtain ⟨h,hp,tc⟩ := seed
      exact ct S sC p (tc.1 h tc.2.1 p ((hp p).mpr (.inl rfl)))
    have yc : M.mem y C := by
      obtain ⟨h,hp,tc⟩ := seed
      exact ct S sC y (tc.1 h tc.2.1 y ((hp y).mpr (.inr rfl)))
    obtain ⟨b,bb,bp⟩ := model.2.2.onto p pc
    obtain ⟨v,vb,vy⟩ := model.2.2.onto y yc
    obtain ⟨u,ub,ua⟩ := model.2.2.onto a ac
    obtain ⟨s,sb,sS⟩ := model.2.2.onto S sC
    obtain ⟨bh,bd⟩ := (model.1 b).mp bb
    obtain ⟨vh,vd⟩ := (model.1 v).mp vb
    obtain ⟨uh,ud⟩ := (model.1 u).mp ub
    obtain ⟨sh,sd⟩ := (model.1 s).mp sb
    refine ⟨E,eX,D,dX,b,bh,v,vh,u,uh,s,sh,?_,sd,ud,vd,bd,?_,?_,?_,?_,?_⟩
    · exact (vp_valid_graph_iff Z prod pow).mpr ⟨B,L,C,F,model⟩
    · exact (vp_bisim_root_iff Z prod pow mod₀.1 model.1 mod₀.2.1 model.2.1 mod₀.2.2 model.2.2 ip bp).mpr rfl
    · exact (vp_bisim_root_iff Z prod pow mod₁.1 model.1 mod₁.2.1 model.2.1 mod₁.2.2 model.2.2 jy vy).mpr rfl
    · exact (vp_bisim_root_iff Z prod pow mod₂.1 model.1 mod₂.2.1 model.2.1 mod₂.2.2 model.2.2 ka ua).mpr rfl
    · exact (vp_seed_graph_exact Z prod pow model bp vy sS).mpr seed
    · exact (vp_graph_ready_exact Z (X:=X) model empty sS).mpr ready

#print axioms vp_diagram_small
#print axioms vp_constructible_graph_exact
end UltimateL.RouteCol

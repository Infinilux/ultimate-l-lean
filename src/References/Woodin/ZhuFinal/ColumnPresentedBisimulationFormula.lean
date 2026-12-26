import ColumnPresentedBisimulation
namespace UltimateL.RouteCol
open YesMetaZFC.SetTheory Definitional.Project InnerModel InnerModel.Relative Descriptive Internal Pmax LargeCardinal FilterZF Ideal
open UltimateL.Sealing UltimateL.Intro UltimateL.Intro.RankMarker UltimateL.Intro.Remark44.Bounded UltimateL.Intro.WeakCollapse
open UltimateL.HODSeat.RelativeDegree UltimateL.Intro.Wadge UltimateL.RouteUniform
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "I" => kp_pair_l K

def vpBisim : VpSmall 2 4 := (VpSmall.exR (VpSmall.and (.bit 0 0 1) (VpSmall.allO (VpSmall.allO (VpSmall.imp (.bit 0 1 0) (VpSmall.and (.bit 1 1 1) (VpSmall.and (.bit 3 0 0) (VpSmall.and (VpSmall.allO (VpSmall.imp (VpSmall.and (.bit 1 0 0) (.bit 2 0 2)) (VpSmall.exO (VpSmall.and (.bit 3 0 0) (VpSmall.and (.bit 4 0 2) (.bit 0 1 0)))))) (VpSmall.allO (VpSmall.imp (VpSmall.and (.bit 3 0 0) (.bit 4 0 1)) (VpSmall.exO (VpSmall.and (.bit 1 0 0) (VpSmall.and (.bit 2 0 3) (.bit 0 0 1))))))))))))))

set_option maxHeartbeats 2400000 in
theorem vp_bisim_native_read {η P X D E B L D' E' B' L' s t : M.Domain}
    (prod : M.IsCartesianProduct I P η η) (pow : M.IsPowerSetOf X P)
    (d₁ : ∀i,M.mem i B↔M.mem i η∧Rd_entry_d i i D)
    (d₂ : ∀i,M.mem i B'↔M.mem i η∧Rd_entry_d i i D')
    (r₁ : ∀i j,Rd_entry_d i j L↔M.mem i B∧M.mem j B∧Rd_entry_d i j E)
    (r₂ : ∀i j,Rd_entry_d i j L'↔M.mem i B'∧M.mem j B'∧Rd_entry_d i j E') :
    vpBisim.nativeTruth η X (fun i=>[s,t].get i) (fun i=>[D,E,D',E'].get i)↔
      ∃H,M.mem H X∧Rd_entry_d s t H∧VpBackForth B L B' L' H := by
  simp only [vpBisim,vpAllO_read,vpImp_read,VpSmall.nativeTruth]
  constructor
  · rintro ⟨H,hX,st,bf⟩
    refine ⟨H,hX,st,?_⟩
    intro i j ij
    obtain ⟨v,vij,vh⟩ := ij
    obtain ⟨u,uh,w,wh,vuw⟩ := (prod v).mp ((pow H).mp hX v vh)
    obtain ⟨rfl,rfl⟩ := I.injective vuw vij
    obtain ⟨id,jd,fwd,bwd⟩ := bf _ uh _ wh ⟨v,vij,vh⟩
    have ib := (d₁ _).mpr ⟨uh,id⟩
    have jb := (d₂ _).mpr ⟨wh,jd⟩
    refine ⟨ib,jb,?_,?_⟩
    · intro k kb ki
      obtain ⟨kh,kd⟩ := (d₁ k).mp kb
      obtain ⟨r,rh,rd,rj,kr⟩ := fwd k kh ⟨kd,((r₁ _ _).mp ki).2.2⟩
      have rb := (d₂ r).mpr ⟨rh,rd⟩
      exact ⟨r,rb,(r₂ _ _).mpr ⟨rb,jb,rj⟩,kr⟩
    · intro r rb rj
      obtain ⟨rh,rd⟩ := (d₂ r).mp rb
      obtain ⟨k,kh,kd,ki,kr⟩ := bwd r rh ⟨rd,((r₂ _ _).mp rj).2.2⟩
      have kb := (d₁ k).mpr ⟨kh,kd⟩
      exact ⟨k,kb,(r₁ _ _).mpr ⟨kb,ib,ki⟩,kr⟩
  · rintro ⟨H,hX,st,bf⟩
    refine ⟨H,hX,st,?_⟩
    intro i ih j jh ij
    obtain ⟨ib,jb,fwd,bwd⟩ := bf i j ij
    refine ⟨((d₁ i).mp ib).2,((d₂ j).mp jb).2,?_,?_⟩
    · rintro u uh ⟨ud,ui⟩
      have ub := (d₁ u).mpr ⟨uh,ud⟩
      obtain ⟨v,vb,vj,uv⟩ := fwd u ub ((r₁ _ _).mpr ⟨ub,ib,ui⟩)
      obtain ⟨vh,vd⟩ := (d₂ v).mp vb
      exact ⟨v,vh,vd,((r₂ _ _).mp vj).2.2,uv⟩
    · rintro v vh ⟨vd,vj⟩
      have vb := (d₂ v).mpr ⟨vh,vd⟩
      obtain ⟨u,ub,ui,uv⟩ := bwd v vb ((r₂ _ _).mpr ⟨vb,jb,vj⟩)
      obtain ⟨uh,ud⟩ := (d₁ u).mp ub
      exact ⟨u,uh,ud,((r₁ _ _).mp ui).2.2,uv⟩

theorem vp_bisim_root_iff {η P X D E B L C F D' E' B' L' C' F' s t x y : M.Domain}
    (prod : M.IsCartesianProduct I P η η) (pow : M.IsPowerSetOf X P)
    (d₁ : ∀i,M.mem i B↔M.mem i η∧Rd_entry_d i i D)
    (d₂ : ∀i,M.mem i B'↔M.mem i η∧Rd_entry_d i i D')
    (r₁ : ∀i j,Rd_entry_d i j L↔M.mem i B∧M.mem j B∧Rd_entry_d i j E)
    (r₂ : ∀i j,Rd_entry_d i j L'↔M.mem i B'∧M.mem j B'∧Rd_entry_d i j E')
    (iso₁ : Wc_iso_d B L C F) (iso₂ : Wc_iso_d B' L' C' F')
    (sx : Rd_entry_d s x F) (ty : Rd_entry_d t y F') :
    vpBisim.nativeTruth η X (fun i=>[s,t].get i) (fun i=>[D,E,D',E'].get i)↔x=y := by
  rw [vp_bisim_native_read Z prod pow d₁ d₂ r₁ r₂]
  constructor
  · rintro ⟨H,hX,st,bf⟩
    exact vp_bisim_equal Z iso₁ iso₂ bf st sx ty
  · intro eq
    obtain ⟨H,hX,bf,read⟩ := vp_bisim_overlap Z prod pow
      (fun i ib=>((d₁ i).mp ib).1) (fun i ib=>((d₂ i).mp ib).1) iso₁ iso₂
    exact ⟨H,hX,(read _ _).mpr ⟨x,sx,eq ▸ ty⟩,bf⟩

#print axioms vp_bisim_native_read
#print axioms vp_bisim_root_iff
end UltimateL.RouteCol

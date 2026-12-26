import ColumnVpODPreserveVote
namespace UltimateL.RouteCol
open YesMetaZFC.SetTheory Definitional.Project InnerModel InnerModel.Relative Descriptive Internal Pmax LargeCardinal FilterZF
open UltimateL.Sealing UltimateL.Intro UltimateL.HODSeat.RelativeDegree
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K

/-- The true cone-preservation core of Koellner--Woodin Lemma 6.16.
OD(D,U) is essential, and the countable intersection is made internally. -/
theorem vp_od_preservation_on_large {w p a D U F : M.Domain}
    (hw : M.IsOmega w) (oa : M.IsOrdinal a)
    (ff : M.IsSetFunctionFromTo J F w a) (fo : M.IsSetSurjectiveOnto J F w a)
    (odD : Ob_d p D) (odU : Ob_d p U)
    (ult : Maximal_d (ℳ:=M) D U) (cc : Cc_d w D U) :
    ∃ B,M.mem B U∧∀d,M.mem d B→∀y,M.MemberSubset y a→
      (∃q,KPair_d M q p d∧Ob_d q y)→Ob_d p y := by
  obtain ⟨Y,Yod,Yr⟩ := vp_od_limit Z oa odD odU
  obtainₛ C,cr := ⟪d∈D | ∃ y,VpODBadPick(p,a,d,y)⟫
  obtainₛ B,br := ⟪d∈D | ¬∃ y,VpODBadPick(p,a,d,y)⟫
  obtainₛ P,pw := ⟪𝒫(D)⟫
  have dec := maximal_decides_d K pw ult (fun d dc=>((cr d).mp dc).1)
    (fun d=>(br d).trans (and_congr_right fun dd=>not_congr ((cr d).trans (and_iff_right dd)).symm))
  rcases dec with cu|bu
  · exfalso
    obtainₛ (point) G,gf,gr := ⟪n∈w ↦ H∈U | ∃i∈a,rd_entry0_sat_l(n,i,F) ∧
      ∀d,d∈H↔d∈C ∧ ( (∃ y,VpODBadPick(p,a,d,y) ∧ i∈y) ↔ i∈Y )⟫ using J
    case value =>
      intro n nw
      obtain ⟨i,ia,ni⟩ := ff.2.2 n nw
      obtainₛ V,vr := ⟪d∈D | ∃y,VpODBadPick(p,a,d,y)∧i∈y⟫
      obtainₛ Vc,vcr := ⟪d∈D | ¬∃y,VpODBadPick(p,a,d,y)∧i∈y⟫
      obtainₛ H,hr := ⟪d∈C | ((∃ y,VpODBadPick(p,a,d,y)∧i∈y)↔i∈Y)⟫
      have hu : M.mem H U := by
        by_cases iy : M.mem i Y
        · obtain ⟨_,V',vu,vr'⟩ := (Yr i).mp iy
          have eq : V=V' := Z.1.eq_of_same_members _ _ (fun d=>(vr d).trans (vr' d).symm)
          obtain ⟨A,au,ac,av⟩ := ult.1.2.2.2 C V cu (eq.symm ▸ vu)
          exact ult.1.2.2.1 A H au (fun d da=>(hr d).mpr
            ⟨ac d da,iff_of_true ((vr d).mp (av d da)).2 iy⟩)
            (fun d dh=>((cr d).mp ((hr d).mp dh).1).1)
        · have vu : ¬ M.mem V U := fun h=>iy ((Yr i).mpr ⟨ia,V,h,vr⟩)
          have vcu := (maximal_decides_d K pw ult (fun d dv=>((vr d).mp dv).1)
            (fun d=>(vcr d).trans (and_congr_right fun dd=>not_congr ((vr d).trans (and_iff_right dd)).symm))).resolve_left vu
          obtain ⟨A,au,ac,av⟩ := ult.1.2.2.2 C Vc cu vcu
          exact ult.1.2.2.1 A H au (fun d da=>(hr d).mpr
            ⟨ac d da,iff_of_false ((vcr d).mp (av d da)).2 iy⟩)
            (fun d dh=>((cr d).mp ((hr d).mp dh).1).1)
      refine ⟨H,hu,⟨i,ia,ni,hr⟩,?_⟩
      rintro V' ⟨j,ja,nj,law⟩
      obtain rfl := ff.1.2 n i j ni nj
      exact Z.1.eq_of_same_members H V' (fun d=>(hr d).trans (law d).symm)
    obtain ⟨d,_,all⟩ := cc G (fn0_of_function_l K gf)
    obtain ⟨n,_,nw⟩ := hw.1.1
    obtain ⟨H,_,nh⟩ := gf.2.2 n nw
    obtain ⟨_,_,_,_,law⟩ := (gr n H).mp nh
    obtain ⟨_,y,pick⟩ := (cr d).mp ((law d).mp (all n H nw nh)).1
    have eq : y=Y := Z.1.eq_of_same_members _ _ (fun i=>by
      by_cases ia : M.mem i a
      · obtain ⟨n,nw,ni⟩ := fo i ia
        obtain ⟨H,_,nh⟩ := gf.2.2 n nw
        obtain ⟨_,j,_,nj,law⟩ := (gr n H).mp nh
        obtain rfl := ff.1.2 n i j ni nj
        exact (show M.mem i y↔∃ z,VpODBadPick Z p a d z∧M.mem i z from
          ⟨fun h=>⟨y,pick,h⟩,fun ⟨z,zp,iz⟩=>(vp_od_bad_pick_unique Z pick zp).symm ▸ iz⟩).trans
            ((law d).mp (all n H nw nh)).2
      · exact iff_of_false (fun h=>ia (pick.1 i h)) (fun h=>ia ((Yr i).mp h).1))
    exact pick.2.1 (eq.symm ▸ Yod)
  · refine ⟨B,bu,?_⟩
    intro d db y ys od
    by_cases yes : Ob_d p y
    · exact yes
    · exact (((br d).mp db).2 (vp_od_bad_pick Z ⟨y,ys,yes,od⟩)).elim

#print axioms vp_od_preservation_on_large
end UltimateL.RouteCol

import UBRelativeOrdinalOrder
namespace UltimateL.HODSeat.RelativeDegree
open YesMetaZFC.SetTheory Definitional.Project InnerModel Internal Descriptive LargeCardinal FilterZF Ideal
open UltimateL.Intro UltimateL.Intro.RankMarker UltimateL.Intro.Wadge UltimateL.Intro.WeakCollapse
open UltimateL.Intro.Remark44.Bounded UltimateL.Sealing.Reduction InnerModel.Relative Pmax
open YesMetaZFC.Model.Forcing.Internal UltimateL.Sealing
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "J" => kp_pair_l (ZF.modelsKP Z)
local_alias "K" => ZF.modelsKP Z

set_predicate RelHereLt / relHereLt_m (d g h) in M :=
  ⟪∃ v t,rd_entry0_sat_l(d,v,g) ∧ rd_entry0_sat_l(d,t,h) ∧ v ∈ t⟫

/-- No actual internal sequence of sections descends modulo a countably
complete filter. Select the exact truth set of each adjacent descent;
CC returns a single ground degree common to all of them. Foundation
on the true evaluation range then contradicts the descent. -/
theorem relative_no_descending {w D F V U X Y seq : M.Domain}
    (hw : M.IsOmega w) (ultra : Maximal_d (ℳ:=M) D U) (cc : FilterZF.Cc_d w D U)
    (secs : RelSectionSet D F V X) (sub : M.MemberSubset Y X)
    (sf : M.IsSetFunctionFromTo J seq w Y)
    (descending : ∀ i j g h,M.SuccessorOf j i → Rd_entry_d i g seq → Rd_entry_d j h seq → RelLt U h g) :
    False := by
  obtainₛ (point) C,cf,read := ⟪i ∈ w ↦ A ∈ U | ∃ j ∈ w,∃ g h,
    KP.succ0_sat_l(j,i) ∧ rd_entry0_sat_l(i,g,seq) ∧ rd_entry0_sat_l(j,h,seq) ∧
    ∀ d,d ∈ A ↔ d ∈ D ∧ RelHereLt(d,h,g)⟫ using J
  case value =>
    intro i iw
    obtain ⟨j,success,jw⟩ := hw.1.2 i iw
    obtain ⟨g,_,ig⟩ := sf.2.2 i iw
    obtain ⟨h,_,jh⟩ := sf.2.2 j jw
    obtain ⟨B,bu,b⟩ := descending i j g h success ig jh
    obtainₛ A,a := ⟪d ∈ D | RelHereLt(d,h,g)⟫
    have au := ultra.1.2.2.1 B A bu (fun d db => (a d).mpr ⟨ultra.1.1 B bu d db,b d db⟩)
      (fun d da => ((a d).mp da).1)
    refine ⟨A,au,⟨j,jw,g,h,success,ig,jh,a⟩,?_⟩
    rintro A' ⟨j',_,g',h',success',ig',jh',a'⟩
    have eqj : j'=j := Z.1.eq_of_same_members _ _ fun x => (success' x).trans (success x).symm
    subst j'
    have eqg : g'=g := sf.1.2 i g' g ig' ig
    subst g'
    have eqh : h'=h := sf.1.2 j h' h jh' jh
    subst h'
    exact Z.1.eq_of_same_members _ _ fun d => (a d).trans (a' d).symm
  obtain ⟨d,dd,hit⟩ := cc C (fn0_of_function_l K cf)
  obtainₛ A,ar := ⟪v ∈ V | ∃ i ∈ w, ∃ g,rd_entry0_sat_l(i,g,seq) ∧ rd_entry0_sat_l(d,v,g)⟫
  obtain ⟨z,_,zw⟩ := hw.1.1
  obtain ⟨g,gy,zg⟩ := sf.2.2 z zw
  have gf := fn0_function_l K ((secs g).mp (sub g gy)).1
  obtain ⟨v,vV,dv⟩ := gf.2.2 d dd
  obtain ⟨t,ta,min⟩ := KP.mem_minimal_exists_d K
    (show ∃ v,M.mem v A from ⟨v,(ar v).mpr ⟨vV,z,zw,g,zg,dv⟩⟩)
  obtain ⟨_,i,iw,g,ig,dt⟩ := (ar t).mp ta
  obtain ⟨B,_,ib⟩ := cf.2.2 i iw
  obtain ⟨_,j,jw,g',h,succ,ig',jh,test⟩ := (read i B).mp ib
  have eq : g'=g := sf.1.2 i g' g ig' ig
  subst g'
  obtain ⟨_,u,t',du,dt',ut⟩ := (test d).mp (hit i B iw ib)
  have gf := fn0_function_l K ((secs g).mp (sub g (sf.output_mem_of_pairMember ig))).1
  have hf := fn0_function_l K ((secs h).mp (sub h (sf.output_mem_of_pairMember jh))).1
  have eq : t'=t := gf.1.2 d t' t dt' dt
  subst t'
  exact min u ((ar u).mpr ⟨hf.output_mem_of_pairMember du,j,jw,h,jh,du⟩) ut

/-- Strict order on the true quotient is internally wellfounded with
DC and countable completeness. DC acts only on a set of sections. -/
theorem relative_ordinal_wellorder {w D F V U X Q L : M.Domain}
    (hw : M.IsOmega w) (dc : Dc_d J w) (ultra : Maximal_d (ℳ:=M) D U)
    (cc : FilterZF.Cc_d w D U) (secs : RelSectionSet D F V X) (quo : RelQuotient U X Q)
    (lin : M.IsSetCodedLinearOrder J L Q)
    (law : ∀ q r,Rd_entry_d q r L ↔ M.mem q Q ∧ M.mem r Q ∧ RelClassLt U q r) :
    M.IsSetCodedWellOrder J L Q := by
  refine ⟨lin,fun B bsub bne => ?_⟩
  apply Classical.byContradiction
  intro no
  obtainₛ Y,sy := ⟪g ∈ X | ∃ q ∈ B,g ∈ q⟫
  obtain ⟨q,qB⟩ := bne
  obtain ⟨g,gX,gq⟩ := (quo q).mp (bsub q qB)
  have gY := (sy g).mpr ⟨gX,q,qB,class_contains Z ultra.1 secs gX gq⟩
  obtainₛ P,_rel,rp := ⟪g,h ∈ Y | RelLt(U,h,g)⟫ using J
  have serial v (vY : M.mem v Y) : ∃ h,M.mem h Y ∧ Rd_entry_d v h P := by
    obtain ⟨_,q,qB,vq⟩ := (sy v).mp vY
    have qq := bsub q qB
    have below : ∃ r,M.mem r B ∧ Rd_entry_d r q L := by
      apply Classical.byContradiction
      intro absent
      apply no
      refine ⟨q,qB,fun r rB => ?_⟩
      rcases lin.2.2 q qq r (bsub r rB) with eq|lt|gt
      · exact .inl eq
      · exact .inr lt
      · exact (absent ⟨r,rB,gt⟩).elim
    obtain ⟨r,rB,rq⟩ := below
    have rQ := bsub r rB
    obtain ⟨h,hX,hr⟩ := (quo r).mp rQ
    have hr' := class_contains Z ultra.1 secs hX hr
    have hY := (sy h).mpr ⟨hX,r,rB,hr'⟩
    exact ⟨h,hY,(rp v h).mpr ⟨vY,hY,(classLt_read Z ultra.1 secs quo rQ qq hr' vq).mp
      ((law r q).mp rq).2.2⟩⟩
  obtain ⟨seq,sf,_,chain⟩ := dc Y P g gY serial
  exact relative_no_descending Z hw ultra cc secs (fun g gY => ((sy g).mp gY).1) sf
    (fun i j g h succ ig jh => ((rp g h).mp (chain i j g h succ ig jh)).2.2)

#print axioms relative_no_descending
#print axioms relative_ordinal_wellorder
end UltimateL.HODSeat.RelativeDegree

import UltimateL_Woodin44MSMinimumLabels

/-! Genuine measured quotient charts fix every countable ordinal
below the original ordinal ceiling. Countable completeness is the
weak internal convention actually used by Rq_measure_pool_d. -/
namespace UltimateL.Woodin44.MSCandidate
open YesMetaZFC.SetTheory Definitional.Project InnerModel Descriptive Internal Pmax LargeCardinal
open YesMetaZFC.Model.Forcing.Internal UltimateL.Sealing
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "I" => kp_pair_l K

/-- Internal countable range modulo a measure-one set suffices for a
genuine measure-one constant fiber. No AC, external enumeration or
closure of the filter under external countable families is involved. -/
theorem ms_large_countable_fiber {w X U D e f A : M.Domain} (hw : M.IsOmega w)
    (ul : FilterZF.Maximal_d (ℳ:=M) X U) (cc : FilterZF.Cc_d w X U)
    (inj : M.IsSetInjectionFromTo I e D w) (au : M.mem A U)
    (land : ∀ i, M.mem i A → ∃ d, M.mem d D ∧ Rd_entry_d i d f) :
    ∃ d T, M.mem d D ∧ M.mem T U ∧ ∀ i, M.mem i T → Rd_entry_d i d f := by
  classical
  apply Classical.byContradiction
  intro no
  obtainₛ pow,power := ⟪𝒫(X)⟫
  have uniq n B C (bf : ∀ i, M.mem i B ↔ M.mem i A ∧
          ¬∃ d, M.mem d D ∧ Rd_entry_d d n e ∧ Rd_entry_d i d f)
      (cf : ∀ i, M.mem i C ↔ M.mem i A ∧
          ¬∃ d, M.mem d D ∧ Rd_entry_d d n e ∧ Rd_entry_d i d f) : B=C :=
    Z.1.eq_of_same_members _ _ fun i => (bf i).trans (cf i).symm
  have masks n : ∃ B, M.mem B U ∧ ∀ i, M.mem i B ↔ M.mem i A ∧
          ¬∃ d, M.mem d D ∧ Rd_entry_d d n e ∧ Rd_entry_d i d f := by
    obtainₛ F,fr := ⟪i ∈ A | ∃ d ∈ D, rd_entry0_sat_l(d,n,e) ∧ rd_entry0_sat_l(i,d,f)⟫
    obtainₛ V,vr := ⟪i ∈ X | i ∉ F⟫
    obtainₛ B,br := ⟪i ∈ A | i ∉ F⟫
    have notF (fu : M.mem F U) : False := by
      obtain ⟨i,iF⟩ := ul.2.1 F fu
      obtain ⟨_,d,dD,dn,_⟩ := (fr i).mp iF
      apply no
      refine ⟨d,F,dD,fu,?_⟩
      intro j jF
      obtain ⟨_,c,_,cn,jc⟩ := (fr j).mp jF
      exact inj.2 c d n cn dn ▸ jc
    have vu := (FilterZF.maximal_decides_d K power ul (fun i hi => ul.1.1 A au i ((fr i).mp hi).1) vr).resolve_left notF
    obtain ⟨H,hu,hA,hV⟩ := ul.1.2.2.2 A V au vu
    have bu := ul.1.2.2.1 H B hu (fun i hi => (br i).mpr ⟨hA i hi,((vr i).mp (hV i hi)).2⟩)
      (fun i hi => ul.1.1 A au i ((br i).mp hi).1)
    exact ⟨B,bu,fun i => (br i).trans ⟨fun ⟨ia,neg⟩ => ⟨ia,fun g => neg ((fr i).mpr ⟨ia,g⟩)⟩,
      fun ⟨ia,neg⟩ => ⟨ia,fun g => neg ((fr i).mp g).2⟩⟩⟩
  obtainₛ F,fn,rd := ⟪n ∈ w ↦ B ∈ U | ∀ i, i ∈ B ↔ i ∈ A ∧
     ¬∃ d ∈ D, rd_entry0_sat_l(d,n,e) ∧ rd_entry0_sat_l(i,d,f)⟫ using I
  case bound =>
    intro n B _ bd
    obtain ⟨C,cU,cd⟩ := masks n
    exact uniq n C B cd bd ▸ cU
  obtain ⟨i,_,all⟩ := cc F (fn0_of_function_l K fn)
  obtain ⟨o,_,ow⟩ := hw.1.1
  obtain ⟨B,_,oB⟩ := fn.2.2 o ow
  have ia := ((((rd o B).mp oB).2 i).mp (all o B ow oB)).1
  obtain ⟨d,dD,id⟩ := land i ia
  obtain ⟨n,nw,dn⟩ := inj.1.2.2 d dD
  obtain ⟨V,_,nV⟩ := fn.2.2 n nw
  exact ((((rd n V).mp nV).2 i).mp (all n V nw nV)).2 ⟨d,dD,dn,id⟩

set_predicate MSChartConstant / msChartConstant_m (X q a b) in M :=
  ⟪∃ f, rd_entry0_sat_l(f,b,q) ∧ ∀ i ∈ X, rd_entry0_sat_l(i,a,f)⟫

/-- In the real Rq_ordinal_quotient chart, the class of const(a)
has exactly ordinal a, for every a below theta admitting an actual
countable enumeration (presented by injection). -/
theorem ms_chart_fixes_countable {w X U θ G δ q a j : M.Domain} (hw : M.IsOmega w)
    (oθ : M.IsOrdinal θ) (ul : FilterZF.Maximal_d (ℳ:=M) X U) (cc : FilterZF.Cc_d w X U)
    (quot : Rq_ordinal_quotient_d Z X θ U G δ q) (aθ : M.mem a θ)
    (inj : M.IsSetInjectionFromTo I j a w) :
    MSChartConstant X q a a ∧ ∀ b, MSChartConstant X q a b → b=a := by
  have some {t} (tθ : M.mem t θ) : ∃ r, MSChartConstant X q t r := by
    obtainₛ f,fn,law := ⟪X ↦ t⟫ using I via tθ
    obtain ⟨r,_,fr⟩ := quot.function.2.2 f ((quot.space f).mpr fn)
    exact ⟨r,f,fr,fun i ix => (law i t).mpr ⟨ix,rfl⟩⟩
  have one {t r s} (old : MSChartConstant X q t r) (new : MSChartConstant X q t s) : r=s := by
    obtain ⟨f,fr,fc⟩ := old
    obtain ⟨g,gs,gc⟩ := new
    obtain ⟨i,ix⟩ := ul.2.1 X ul.1.2.1
    have tθ := ((quot.space f).mp (quot.function.input_mem_of_pairMember fr)).output_mem_of_pairMember (fc i ix)
    exact ((quot.read f g r s fr gs).1).mpr ⟨X,ul.1.2.1,fun i h => ⟨t,tθ,fc i h,gc i h⟩⟩
  obtainₛ A,ar := ⟪a ∪ {a}⟫
  obtainₛ Bad,br := ⟪t ∈ A | ¬ MSChartConstant(X,q,t,t)⟫
  have good : ∀ t, M.mem t A → MSChartConstant X q t t := by
    intro t tA
    apply Classical.byContradiction
    intro nt
    obtain ⟨t,tB,least⟩ := KP.mem_minimal_exists_d K ⟨t,(br t).mpr ⟨tA,nt⟩⟩
    obtain ⟨tA,bad⟩ := (br t).mp tB
    have teq := (ar t).mp tA
    have toθ := teq.elim (fun ta => oθ.transitive a aθ t ta) (fun eq => eq ▸ aθ)
    have sub : M.MemberSubset t a := teq.elim (fun ta => (oθ.mem aθ).transitive.memberSubset ta) (fun eq => eq ▸ fun _ h => h)
    have ih {d} (dt : M.mem d t) : MSChartConstant X q d d := by
      apply Classical.byContradiction
      intro nd
      exact least d ((br d).mpr ⟨(ar d).mpr (.inl (sub d dt)),nd⟩) dt
    obtain ⟨r,f,fr,fc⟩ := some toθ
    have rδ := quot.function.output_mem_of_pairMember fr
    have eq : r=t := Z.1.eq_of_same_members _ _ fun b => by
      constructor
      · intro low
        obtain ⟨g,_,gb⟩ := quot.onto b (quot.ordinal.transitive r rδ b low)
        obtain ⟨E,eU,points⟩ := ((quot.read g f b r gb fr).2).mp low
        have land i (ie : M.mem i E) : ∃ d, M.mem d t ∧ Rd_entry_d i d g := by
          obtain ⟨d,_,d',_,ig,if',dd⟩ := points i ie
          obtain rfl := ((quot.space f).mp (quot.function.input_mem_of_pairMember fr)).1.2 i d' t if' (fc i (ul.1.1 E eU i ie))
          exact ⟨d,dd,ig⟩
        obtainₛ j',jc := ⟪j ↾ t⟫ using I
        have jt : M.IsSetInjectionFromTo I j' t w := ⟨jc.isSetFunctionFromTo inj.1 sub,fun c d l cl dl =>
          inj.2 c d l ((jc.2 c l).mp cl).2 ((jc.2 d l).mp dl).2⟩
        obtain ⟨d,E',dt,e'U,gcon⟩ := ms_large_countable_fiber Z hw ul cc jt eU land
        obtain ⟨h,hd,hc⟩ := ih dt
        have bd := ((quot.read g h b d gb hd).1).mpr ⟨E',e'U,fun i hi =>
          ⟨d,oθ.transitive t toθ d dt,gcon i hi,hc i (ul.1.1 E' e'U i hi)⟩⟩
        exact bd.symm ▸ dt
      · intro bt
        obtain ⟨g,gb,gc⟩ := ih bt
        exact ((quot.read g f b r gb fr).2).mpr ⟨X,ul.1.2.1,fun i ix =>
          ⟨b,oθ.transitive t toθ b bt,t,toθ,gc i ix,fc i ix,bt⟩⟩
    exact bad ⟨f,eq ▸ fr,fc⟩
  have aa := good a ((ar a).mpr (.inr rfl))
  exact ⟨aa,fun b h => one h aa⟩

include Z in
/-- Read the original countable completeness on the actual chart carrier.
There is no need to assume that a chosen witness to the measure pool
used the identical presentation of the finite words. -/
private theorem chart_cc {w P Pool X U : M.Domain} (pool : Rq_measure_pool_d w P Pool)
    (u : M.mem U Pool) (ul : FilterZF.Maximal_d (ℳ:=M) X U) : FilterZF.Cc_d w X U := by
  obtain ⟨_,Y,_,_,v,cc⟩ := pool U u
  have eq : Y=X := Z.1.eq_of_same_members _ _ fun a =>
    ⟨ul.1.1 Y v.1.2.1 a,v.1.1 X ul.1.2.1 a⟩
  exact eq ▸ cc

/-- The real MS label step, including the original ultrapower prefix map,
is exactly ordinary ordinal comparison whenever its PARENT label is
countable and below theta. No smallness of the child b is assumed. -/
theorem ms_actual_small_label_step_iff {w P Q T Pool θ C J x t n m U V a b e l : M.Domain}
    (hw : M.IsOmega w) (oθ : M.IsOrdinal θ) (pool : Rq_measure_pool_d w P Pool)
    (charts : Rq_pool_quotients_d Z w P θ Pool C J)
    (ct : Rq_candidate_d w P Q T x t) (ft : Fn0_d l Pool t)
    (nU : Rd_entry_d n U t) (mV : Rd_entry_d m V t) (nm : M.MemberSubset n m)
    (aθ : M.mem a θ) (small : M.IsSetInjectionFromTo I e a w) :
    Rq_label_step_d θ J U V a b ↔ M.mem b a := by
  have tf := fn0_function_l K ft
  obtain ⟨c,X,G,δ,q,uc,cq,xx,u,h⟩ := charts.at_l Z (ft.bound_l nU).2 ct nU tf.1.2
  obtain ⟨d,Y,H,γ,r,vd,dr,yy,v,k⟩ := charts.at_l Z (ft.bound_l mV).2 ct mV tf.1.2
  obtain ⟨t₀,j,jf,jlaw,ji,graph,_⟩ := Td_coherent_tower_d.ordinal_prefix_l Z (N:=t) (P:=P) ct.2 nU mV nm ((rq_words_l Z).mp xx)
    ((rq_words_l Z).mp yy) u.1 v.1 h k
  obtain ⟨⟨f,fa,constant⟩,_⟩ := ms_chart_fixes_countable Z hw oθ u (chart_cc Z pool (ft.bound_l nU).2 u) h aθ small
  have ff := fn0_of_function_l K ((h.space f).mp (h.function.input_mem_of_pairMember fa))
  obtain ⟨g,cp⟩ := cp0_exists_l K jf ff
  obtain ⟨c₀,_,gc⟩ := k.function.2.2 g ((k.space g).mpr (fn0_function_l K cp.1))
  have gconst : MSChartConstant Y r a c₀ := ⟨g,gc,fun i hi => by
    obtain ⟨s,sX,is⟩ := jf.2.1 i hi
    exact (cp.value_l jf ff is).mpr (constant s sX)⟩
  have equal := (ms_chart_fixes_countable Z hw oθ v (chart_cc Z pool (ft.bound_l mV).2 v) k aθ small).2 c₀ gconst
  subst c₀
  have fixed : Rq_lift_value_d Y X θ t₀ q r a a := ⟨f,g,fa,gc,cp⟩
  refine (rq_label_step_at_l Z charts.function uc vd cq dr jf jlaw).trans ⟨?_,fun ba => ⟨a,fixed,ba⟩⟩
  rintro ⟨z,lift,bz⟩
  exact ji.1.1.2 a z a ((graph a z).mpr lift) ((graph a a).mpr fixed) ▸ bz

#print axioms ms_actual_small_label_step_iff
#print axioms ms_large_countable_fiber
#print axioms ms_chart_fixes_countable
end UltimateL.Woodin44.MSCandidate

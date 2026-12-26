import ColumnReadyCollapsePrefix
namespace UltimateL.RouteCol
open YesMetaZFC.SetTheory Definitional.Project InnerModel InnerModel.Relative Descriptive Internal Pmax LargeCardinal FilterZF
open UltimateL.Sealing UltimateL.Sealing.Measure UltimateL.Intro UltimateL.Intro.RankMarker UltimateL.Intro.Remark44.Bounded UltimateL.Intro.WeakCollapse
open UltimateL.Sealing.Reduction UltimateL.Intro.Wadge
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "I" => kp_pair_l K
local_alias "K₁" => ZF.models_kpi_l Z
set_option maxHeartbeats 2300000

def VpEnclosed (C a : M.Domain) : Prop := ∃ W,M.mem W C∧M.TransitiveSet W∧M.mem a W

include Z in
theorem vp_enclosed_separation {C U X : M.Domain}
    (rud : Rd_closed_d C) (tr : M.TransitiveSet C) (uc : M.mem U C) (ut : M.TransitiveSet U)
    {n} (φ : Delta0UnarySchema n) (ρ : Env M n)
    (inside : ∀i,VpEnclosed C (ρ.bound i)) (xi : VpEnclosed C X) :
    ∃Y,M.mem Y C∧VpEnclosed C Y∧∀x,M.mem x Y↔M.mem x X∧φ.toUnarySchema.denote ρ x := by
  obtain ⟨T,tc,tt,_,all⟩ := rd_finite_enclosed_l K rud uc ut (X :: List.ofFn ρ.bound) (by
    intro a ha
    rcases List.mem_cons.mp ha with rfl|ha
    · exact xi
    · obtain ⟨i,rfl⟩ := List.mem_ofFn.mp ha
      exact inside i)
  obtain ⟨Y,yc,law⟩ := rd_separation_l K rud tr tc tt φ ρ
    (fun i=>all _ (List.mem_cons_of_mem _ (List.mem_ofFn.mpr ⟨i,rfl⟩))) (all _ (List.mem_cons_self ..))
  obtain ⟨W,wc,wt,_,yw⟩ := rd_bounded_enclosed_l K rud tc tt yc (fun x hx=>
    tt X (all _ (List.mem_cons_self ..)) x ((law x).mp hx).1)
  exact ⟨Y,yc,⟨W,wc,wt,yw⟩,law⟩

set_predicate VpCollReadRow / vp_coll_read_row_m (D E r a J z) in M satisfies vp_coll_read_row_read :=
  ⟪∃v∈J,∃x∈D,kpair0_sat_l(z,v,x)∧∃j∈a,rd_entry0_sat_l(x,j,r)∧
    ∃W∈J,∃F∈J,VpCollPrefix(D,E,r,j,W,F)∧
      ∃y∈D,rd_entry0_sat_l(y,x,E)∧rd_entry0_sat_l(y,v,F)⟫
theorem vp_coll_read_row_delta {n} (D E r a J z : Term n) :
    (vp_coll_read_row_m D E r a J z).IsDelta0 :=
  .existsMem _ (.existsMem _ (.conj (kpair0_delta_l ..) (.existsMem _
    (.conj (rd_entry0_delta_l ..) (.existsMem _ (.existsMem _
      (.conj (vp_coll_prefix_delta ..) (.existsMem _ (.conj (rd_entry0_delta_l ..) (rd_entry0_delta_l ..))))))))))

set_predicate VpCollResultRow / vp_coll_result_row_m (D r a L P z) in M satisfies vp_coll_result_row_read :=
  ⟪∃x∈D,∃u∈P,kpair0_sat_l(z,x,u)∧VpCollBefore(r,a,x)∧rd_fiber0_sat_l(L,x,u)⟫
theorem vp_coll_result_row_delta {n} (D r a L P z : Term n) :
    (vp_coll_result_row_m D r a L P z).IsDelta0 :=
  .existsMem _ (.existsMem _ (.conj (kpair0_delta_l ..)
    (.conj (vp_coll_before_delta ..) (rd_fiber0_delta_l ..))))

set_predicate VpCollAt / vp_coll_at_m (T D E r a) in M using Z.1 satisfies vp_coll_at_read :=
  ⟪∃ b V W F,KP.succ0_sat_l(b,a)∧Relative.ja_value_sat_l(T,b,V)∧W∈V∧F∈V∧VpCollPrefix(D,E,r,a,W,F)⟫

/-- A uniform actual collapse of any ordinal-ranked graph. Its partial maps
and their range sets are present at the (a+1)-st Jensen stage above the
common parameter envelope. No modelhood of the stage is used. -/
theorem vp_coll_prefix_at_stage {T D E r l X h : M.Domain}
    (tt : M.TransitiveSet T) (dt : M.mem D T) (et : M.mem E T)
    (rt : M.mem r T) (lt : M.mem l T)
    (ol : M.IsOrdinal l) (rf : M.IsSetFunctionFromTo I r D l)
    (hf : M.IsSetFunctionFromTo I h D X)
    (down : ∀x y i j,Rd_entry_d x i r→Rd_entry_d y j r→Rd_entry_d y x E→M.mem j i)
    (collapse : ∀x u,Rd_entry_d x u h→∀v,M.mem v u↔∃y,M.mem y D∧Rd_entry_d y x E∧Rd_entry_d y v h) :
    VpCollAt T D E r l := by
  apply ol.inductionWithin (fun a=>VpCollAt T D E r a)
  · obtainₛ B,law := ⟪a∈l | ¬ VpCollAt(T,D,E,r,a)⟫
    exact ⟨B,law⟩
  · intro a oa le ih
    have atT : M.mem a T := by
      rcases le with rfl|la
      · exact lt
      · exact tt l lt a la
    have al : M.MemberSubset a l := le.elim (fun h _ hx=>h ▸ hx) (ol.transitive a)
    obtain ⟨b,suc⟩ := KP.exists_successor K a
    obtain ⟨J,jJ⟩ := ja_value_exists_l T K₁ a
    obtain ⟨V,jV⟩ := ja_value_exists_l T K₁ b
    have step := jh_step_spec_l K₁ (ja_successor_l T K₁ oa suc jJ jV)
    have trJ := ja_transitive_l T K₁ tt jJ
    have trV := ja_transitive_l T K₁ tt jV
    obtain ⟨W,wV,trW,jW⟩ := rd_transitive_enclosed_l K step.1 step.2.2 trJ
    have tj x (xt : M.mem x T) := ja_seed_l T K₁ jJ x xt
    have tw x (xt : M.mem x T) := trW J jW x (tj x xt)
    have enclosed x (xt : M.mem x T) : VpEnclosed V x := ⟨W,wV,trW,tw x xt⟩
    have ej : VpEnclosed V J := ⟨W,wV,trW,jW⟩
    obtain ⟨Q,qV,prod⟩ := step.1.exists_l K .prod step.2.2 (step.2.1 D (tj D dt)) step.2.2
    have qi : VpEnclosed V Q := rd_fun_enclosed_l K step.1 ej (enclosed D dt) ej prod
    let φ : Delta0UnarySchema 5 := {
      code := closedₛ vp_coll_read_row_m (.bound 1) (.bound 2) (.bound 3) (.bound 4) (.bound 5) .newest
      delta0 := deltaₛ vp_coll_read_row_delta .. }
    let ρ : Env M 5 := ⟨fun i=>[D,E,r,a,J].get i,fun _=>D⟩
    obtain ⟨L,lV,li,law⟩ := vp_enclosed_separation Z step.1 trV wV trW φ ρ
      (Fin.cases (enclosed D dt) (Fin.cases (enclosed E et) (Fin.cases (enclosed r rt)
        (Fin.cases (enclosed a atT) (Fin.cases ej (fun i=>i.elim0)))))) qi
    have row z : M.mem z L ↔ M.mem z Q∧VpCollReadRow D E r a J z := by
      rw [law];simp only [schema_read,φ];rw [vp_coll_read_row_read Z.1];rfl
    have old j (ja : M.mem j a) : ∃W F,M.mem W J∧M.mem F J∧VpCollPrefix D E r j W F := by
      obtain ⟨c,C,W,F,sc,jC,wC,fC,pref⟩ := ih j ja
      have csub : M.MemberSubset c a := fun t tc=>((sc t).mp tc).elim
        (fun tj=>oa.transitive j ja t tj) (fun eq=>Z.1.eq_of_same_members t j eq ▸ ja)
      exact ⟨W,F,ja_mono_l T K₁ csub jC jJ W wC,ja_mono_l T K₁ csub jC jJ F fC,pref⟩
    have edges v x : Rd_entry_d v x L↔VpCollBefore r a x∧∃u,Rd_entry_d x u h∧M.mem v u := by
      constructor
      · rintro ⟨p,px,pL⟩
        obtain ⟨_,v',_,x',xd,px',j,ja,xj,W,wj,F,fj,pref,y,yd,yx,yv⟩ := (row p).mp pL
        obtain ⟨rfl,rfl⟩ := kpair_injective_l M px px'
        obtain ⟨u,ux,xu⟩ := hf.2.2 x xd
        have yh := ((vp_coll_prefix_exact Z ol rf hf down collapse pref y v).mp yv).2
        exact ⟨⟨j,ja,xj⟩,u,xu,(collapse x u xu v).mpr ⟨y,yd,yx,yh⟩⟩
      · rintro ⟨⟨j,ja,xj⟩,u,xu,vu⟩
        have xd := hf.input_mem_of_pairMember xu
        obtain ⟨y,yd,yx,yv⟩ := (collapse x u xu v).mp vu
        obtain ⟨i,il,yi⟩ := rf.2.2 y yd
        have ij := down x y j i xj yi yx
        obtain ⟨W,F,wJ,fJ,pref⟩ := old j ja
        have yf := (vp_coll_prefix_exact Z ol rf hf down collapse pref y v).mpr ⟨⟨i,ij,yi⟩,yv⟩
        obtain ⟨p,yp,pF⟩ := yf
        obtain ⟨s,sp,vs⟩ := (kpair_union_l M yp v).mpr (.inr rfl)
        have vJ := trJ s (trJ p (trJ F fJ p pF) s sp) v vs
        obtain ⟨z,vx⟩ := I.total v x
        exact ⟨z,vx,(row z).mpr ⟨(prod z).mpr ⟨v,x,vJ,xd,vx⟩,
          v,vJ,x,xd,vx,j,ja,xj,W,wJ,F,fJ,pref,y,yd,yx,p,yp,pF⟩⟩
    obtain ⟨P,pV,power⟩ := step.1.exists_l K .fibers lV (step.2.1 D (tj D dt)) lV
    have pi : VpEnclosed V P := rd_fun_enclosed_l K step.1 li (enclosed D dt) li power
    obtain ⟨Q',qV',prod'⟩ := step.1.exists_l K .prod (step.2.1 D (tj D dt)) pV (step.2.1 D (tj D dt))
    have qi' : VpEnclosed V Q' := rd_fun_enclosed_l K step.1 (enclosed D dt) pi (enclosed D dt) prod'
    let ψ : Delta0UnarySchema 5 := {
      code := closedₛ vp_coll_result_row_m (.bound 1) (.bound 2) (.bound 3) (.bound 4) (.bound 5) .newest
      delta0 := deltaₛ vp_coll_result_row_delta .. }
    let σ : Env M 5 := ⟨fun i=>[D,r,a,L,P].get i,fun _=>D⟩
    obtain ⟨G,gV,_,glaw⟩ := vp_enclosed_separation Z step.1 trV wV trW ψ σ
      (Fin.cases (enclosed D dt) (Fin.cases (enclosed r rt) (Fin.cases (enclosed a atT)
        (Fin.cases li (Fin.cases pi (fun i=>i.elim0)))))) qi'
    have grow z : M.mem z G↔M.mem z Q'∧VpCollResultRow D r a L P z := by
      rw [glaw];simp only [schema_read,ψ];rw [vp_coll_result_row_read Z.1];rfl
    have fibeq x u (xu : Rd_entry_d x u h) (before : VpCollBefore r a x) :
        Rd_fiber_d L x u := fun v=>⟨fun vu=>(edges v x).mpr ⟨before,u,xu,vu⟩,
          fun edge=>by obtain ⟨_,t,xt,vt⟩ := (edges v x).mp edge
                       exact (hf.1.2 _ _ _ xt xu) ▸ vt⟩
    have gread x u : Rd_entry_d x u G↔VpCollBefore r a x∧Rd_entry_d x u h := by
      constructor
      · rintro ⟨z,xu,zg⟩
        obtain ⟨_,x',xd,u',up,xu',before,fib⟩ := (grow z).mp zg
        obtain ⟨rfl,rfl⟩ := kpair_injective_l M xu xu'
        obtain ⟨v,_,xv⟩ := hf.2.2 x xd
        have eq := Z.1.eq_of_same_members _ _ fun t=>(fib t).trans (fibeq x v xv before t).symm
        exact ⟨before,eq.symm ▸ xv⟩
      · rintro ⟨before,xu⟩
        have xd := hf.input_mem_of_pairMember xu
        have fib := fibeq x u xu before
        have up := (power u).mpr ⟨x,xd,fib⟩
        obtain ⟨z,pair⟩ := I.total x u
        exact ⟨z,pair,(grow z).mpr ⟨(prod' z).mpr ⟨x,u,xd,up,pair⟩,x,xd,u,up,pair,before,fib⟩⟩
    have typ x u (xu : Rd_entry_d x u G) : M.mem u P := by
      obtain ⟨z,pair,zg⟩ := xu
      obtain ⟨_,x',_,u',up,pair',_⟩ := (grow z).mp zg
      obtain ⟨rfl,rfl⟩ := kpair_injective_l M pair pair'
      exact up
    have pre : VpCollPrefix D E r a P G := by
      refine ⟨?_,?_,?_⟩
      · intro p pg
        obtain ⟨_,x,xd,u,up,pair,_⟩ := (grow p).mp pg
        exact ⟨x,xd,u,up,pair⟩
      · intro x xd
        constructor
        · intro before
          obtain ⟨u,_,xu⟩ := hf.2.2 x xd
          have e := (gread x u).mpr ⟨before,xu⟩
          exact ⟨u,typ x u e,e⟩
        · rintro ⟨u,_,xu⟩
          exact ((gread x u).mp xu).1
      · intro x xd u up xu
        obtain ⟨⟨j,ja,xj⟩,xh⟩ := (gread x u).mp xu
        refine ⟨?_,?_⟩
        · intro v vu
          obtain ⟨y,yd,yx,yh⟩ := (collapse x u xh v).mp vu
          obtain ⟨i,il,yi⟩ := rf.2.2 y yd
          exact ⟨y,yd,yx,(gread y v).mpr ⟨⟨i,oa.transitive j ja i (down x y j i xj yi yx),yi⟩,yh⟩⟩
        · intro y yd yx
          obtain ⟨v,_,yv⟩ := hf.2.2 y yd
          obtain ⟨i,il,yi⟩ := rf.2.2 y yd
          exact ⟨v,(collapse x u xh v).mpr ⟨y,yd,yx,yv⟩,
            (gread y v).mpr ⟨⟨i,oa.transitive j ja i (down x y j i xj yi yx),yi⟩,yv⟩⟩
    exact ⟨b,V,P,G,suc,jV,pV,gV,pre⟩

#print axioms vp_coll_prefix_at_stage
end UltimateL.RouteCol


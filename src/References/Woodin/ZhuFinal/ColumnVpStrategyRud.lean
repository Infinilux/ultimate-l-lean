import ColumnVpStrategyReal
import YesMetaZFC.SetTheory.InnerModel.Rudimentary.SetImage
namespace UltimateL.RouteCol
open YesMetaZFC.SetTheory Definitional.Project InnerModel InnerModel.Relative Descriptive Internal Pmax LargeCardinal FilterZF
open UltimateL.Sealing UltimateL.Intro UltimateL.Intro.Wadge UltimateL.HODSeat.RelativeDegree
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "I" => kp_pair_l K
theorem vp_same_length_delta {n} (w s h : Term n) : (vpSameLength_m w s h).IsDelta0 := by
  exact .forallMem _ (.iff (.existsMem _ (rd_entry0_delta_l ..)) (.existsMem _ (rd_entry0_delta_l ..)))

theorem vp_finite_read_delta {n} (w T Q J c y h m : Term n) :
    (vpFiniteRead_m w T Q J c y h m).IsDelta0 := by
  exact .existsMem _ (.existsMem _ (.existsMem _ (.conj (kpair0_delta_l ..)
    (.conj (rd_entry0_delta_l ..) (.conj (vp_same_length_delta ..)
      (.conj (.atom _ _ _) (rd_entry0_delta_l ..)))))))

/-- A rudimentary enclosure, not required to satisfy KP or ZF,
recovers the whole actual prefix-continuous strategic move from a real. -/
theorem vp_rud_prestrategy_decode {w R T Q J c F C U : M.Domain}
    (closed' : Rd_closed_d C) (trans : M.TransitiveSet C)
    (uc : M.mem U C) (ut : M.TransitiveSet U)
    (wu : M.mem w U) (ru : M.mem R U) (tu : M.mem T U)
    (qu : M.mem Q U) (ju : M.mem J U) (cu : M.mem c U)
    (cont : VpStrategicPrestrategy Z w R T F)
    (read : ∀y ν h m,Rd_entry_d y ν F→M.mem h T→
      (Rd_entry_d h m ν↔VpFiniteRead (M:=M) w T Q J c y h m)) :
    M.mem F C := by
  have encl (a : M.Domain) (ha : M.mem a U) : ∃V,M.mem V C∧M.TransitiveSet V∧M.mem a V := ⟨U,uc,ut,ha⟩
  have tc := trans U uc T tu
  have wc := trans U uc w wu
  have rc := trans U uc R ru
  obtain ⟨X,xc,xx⟩ := closed'.exists_l K .prod tc wc tc
  have xprod : M.IsCartesianProduct I X T w := by
    intro v
    exact (xx v).trans ⟨fun ⟨h,m,ht,mw,pair⟩=>⟨h,ht,m,mw,pair⟩,fun ⟨h,ht,m,mw,pair⟩=>⟨h,m,ht,mw,pair⟩⟩
  have xe := rd_fun_enclosed_l K closed' (encl T tu) (encl w wu) (encl T tu) xx
  obtain ⟨P,pc,pp⟩ := closed'.exists_l K .prod xc rc xc
  have pprod : M.IsCartesianProduct I P X R := by
    intro v
    exact (pp v).trans ⟨fun ⟨h,m,ht,mw,pair⟩=>⟨h,ht,m,mw,pair⟩,fun ⟨h,ht,m,mw,pair⟩=>⟨h,m,ht,mw,pair⟩⟩
  have pe := rd_fun_enclosed_l K closed' xe (encl R ru) xe pp
  obtain ⟨B,bc,bt,old,cover⟩ := rd_finite_enclosed_l K closed' uc ut [X,P] (by
    intro a ha
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ha
    exact ha.elim (fun h=>h ▸ xe) (fun h=>h ▸ pe))
  let ρ : Env M 7 := ⟨fun i=>[w,R,T,Q,J,c,X].get i,fun _=>w⟩
  let φ : Delta0UnarySchema 7 := {
    code := closedₛ Formula.existsMem (.bound 2) (Formula.existsMem (.bound 8) (Formula.existsMem (.bound 5) (Formula.existsMem (.bound 4)
      (.conj (kpair0_m (.bound 4) (.bound 2) (.bound 3))
        (.conj (kpair0_m (.bound 2) (.bound 1) .newest)
          (vpFiniteRead_m (.bound 5) (.bound 7) (.bound 8) (.bound 9) (.bound 10) (.bound 3) (.bound 1) .newest))))))
    delta0 := deltaₛ .existsMem _ (.existsMem _ (.existsMem _ (.existsMem _ (.conj (kpair0_delta_l ..)
      (.conj (kpair0_delta_l ..) (vp_finite_read_delta ..)))))) }
  have φread p : φ.toUnarySchema.denote ρ p ↔
      ∃y,M.mem y R∧∃v,M.mem v X∧∃h,M.mem h T∧∃m,M.mem m w∧
        KPair_d M p v y∧KPair_d M v h m∧VpFiniteRead (M:=M) w T Q J c y h m := by
    simp only [φ,ρ,schema_eval,Formula.satisfies_existsMem_iff,Formula.satisfies_conj_iff,kpair0_sat_l Z.1,vpFiniteRead_sat_l Z.1]
    rfl
  have ρb (i : Fin 7) : M.mem (ρ.bound i) B := by
    obtain ⟨n,hn⟩ := i
    rcases n with _|_|_|_|_|_|_|n
    · exact old _ wu
    · exact old _ ru
    · exact old _ tu
    · exact old _ qu
    · exact old _ ju
    · exact old _ cu
    · exact cover X (by simp)
    · omega
  obtain ⟨G,gc,g⟩ := rd_separation_l K closed' trans bc bt φ ρ ρb (cover P (by simp))
  obtain ⟨V,ff,rows⟩ := cont.1
  have fiber {y ν : M.Domain} (yν : Rd_entry_d y ν F) : Rd_fiber_d G y ν := by
    intro v
    have yr := ff.input_mem_of_pairMember yν
    have νf := rows ν (ff.output_mem_of_pairMember yν)
    constructor
    · intro vv
      obtain ⟨h,m,vhm⟩ := νf.1.1 v vv
      have hm : Rd_entry_d h m ν := ⟨v,vhm,vv⟩
      have ht := νf.input_mem_of_pairMember hm
      have mw := νf.output_mem_of_pairMember hm
      have vx := (xprod v).mpr ⟨h,ht,m,mw,vhm⟩
      obtain ⟨p,pvy⟩ := I.total v y
      exact ⟨p,pvy,(g p).mpr ⟨(pprod p).mpr ⟨v,vx,y,yr,pvy⟩,
        (φread p).mpr ⟨y,yr,v,vx,h,ht,m,mw,pvy,vhm,(read y ν h m yν ht).mp hm⟩⟩⟩
    · rintro ⟨p,pvy,pg⟩
      obtain ⟨y',y'r,v',v'x,h,ht,m,mw,p',v'hm,rd⟩ := (φread p).mp ((g p).mp pg).2
      obtain ⟨rfl,rfl⟩ := kpair_injective_l M pvy p'
      obtain ⟨r,rv,hν⟩ := (read y ν h m yν ht).mpr rd
      exact kpair_unique_l M Z.1 rv v'hm ▸ hν
  obtain ⟨Y,yc,yy⟩ := closed'.exists_l K .fibers gc rc gc
  have yeq : ∀D,M.mem D Y↔∃y,M.mem y R∧Rd_fiber_d G y D := yy
  have ge := rd_relation_enclosed_l K closed' bc bt gc (by
    intro p pg
    obtain ⟨y,yr,v,vx,h,ht,m,mw,pvy,_,_⟩ := (φread p).mp ((g p).mp pg).2
    exact ⟨v,y,bt X (cover X (by simp)) v vx,bt R (old R ru) y yr,pvy⟩)
  have ye := rd_fun_enclosed_l K closed' ge (encl R ru) ge yy
  obtain ⟨W,wc',ww⟩ := closed'.exists_l K .prod rc yc rc
  have wprod : M.IsCartesianProduct I W R Y := by
    intro v
    exact (ww v).trans ⟨fun ⟨h,m,ht,mw,pair⟩=>⟨h,ht,m,mw,pair⟩,fun ⟨h,ht,m,mw,pair⟩=>⟨h,m,ht,mw,pair⟩⟩
  have we := rd_fun_enclosed_l K closed' (encl R ru) ye (encl R ru) ww
  obtain ⟨B',b'c,b't,bb',cover'⟩ := rd_finite_enclosed_l K closed' bc bt [G,Y,W] (by
    intro a ha
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ha
    exact ha.elim (fun h=>h ▸ ge) (fun hh=>hh.elim (fun h=>h ▸ ye) (fun h=>h ▸ we)))
  let τ : Env M 3 := ⟨fun i=>[R,Y,G].get i,fun _=>w⟩
  let ψ : Delta0UnarySchema 3 := {
    code := closedₛ Formula.existsMem (.bound 1) (Formula.existsMem (.bound 3)
      (.conj (kpair0_m (.bound 2) (.bound 1) .newest) (rd_fiber0_m (.bound 5) (.bound 1) .newest)))
    delta0 := deltaₛ .existsMem _ (.existsMem _ (.conj (kpair0_delta_l ..) (rd_fiber0_delta_l ..))) }
  have ψread p : ψ.toUnarySchema.denote τ p↔∃y,M.mem y R∧∃ν,M.mem ν Y∧KPair_d M p y ν∧Rd_fiber_d G y ν := by
    simp only [ψ,τ,schema_eval,Formula.satisfies_existsMem_iff,Formula.satisfies_conj_iff,kpair0_sat_l Z.1,rd_fiber0_sat_l Z.1]
    rfl
  obtain ⟨F',f'c,f'⟩ := rd_separation_l K closed' trans b'c b't ψ τ
    (Fin.cases (bb' _ (old R ru)) (Fin.cases (cover' Y (by simp))
      (Fin.cases (cover' G (by simp)) (fun i=>i.elim0)))) (cover' W (by simp))
  have same : F'=F := Z.1.eq_of_same_members _ _ fun p=>by
    constructor
    · intro hp
      obtain ⟨y,yr,ν,νy,pyν,νfiber⟩ := (ψread p).mp ((f' p).mp hp).2
      obtain ⟨ν',ν'v,yν'⟩ := ff.2.2 y yr
      have eq : ν=ν' := Z.1.eq_of_same_members _ _ fun v=>(νfiber v).trans (fiber yν' v).symm
      obtain rfl := eq
      obtain ⟨p',pp',p'f⟩ := yν'
      exact kpair_unique_l M Z.1 pp' pyν ▸ p'f
    · intro hp
      obtain ⟨y,ν,pair⟩ := ff.1.1 p hp
      have yν : Rd_entry_d y ν F := ⟨p,pair,hp⟩
      have yr := ff.input_mem_of_pairMember yν
      have νy := (yeq ν).mpr ⟨y,yr,fiber yν⟩
      exact (f' p).mpr ⟨(wprod p).mpr ⟨y,yr,ν,νy,pair⟩,(ψread p).mpr ⟨y,yr,ν,νy,pair,fiber yν⟩⟩
  exact same ▸ f'c

#print axioms vp_rud_prestrategy_decode
end UltimateL.RouteCol


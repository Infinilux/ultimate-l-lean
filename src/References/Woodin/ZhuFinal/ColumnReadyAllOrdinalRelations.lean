import ColumnReadyAllFiberSubsets
import YesMetaZFC.SetTheory.Ord.Code.SquareCertificate
namespace UltimateL.RouteCol
open YesMetaZFC.SetTheory Definitional.Project InnerModel InnerModel.Relative Descriptive Internal Pmax LargeCardinal FilterZF
open UltimateL.Sealing UltimateL.Sealing.Measure UltimateL.Intro UltimateL.Intro.RankMarker UltimateL.Intro.Remark44.Bounded UltimateL.Intro.WeakCollapse
open UltimateL.Sealing.Reduction UltimateL.Intro.Wadge
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "I" => kp_pair_l K
local_alias "K₁" => ZF.models_kpi_l Z
set_option maxHeartbeats 2600000

set_predicate VpReadyPairValue / vp_ready_pair_value_m (w R f g F κ D z) in M satisfies vp_ready_pair_value_read :=
  ⟪∃r∈R,∃p∈D,kpair0_sat_l(z,r,p)∧∃x∈R,∃y∈R,GhCodePair(w,f,g,x,y,r)∧
    ∃i∈κ,∃j∈κ,rd_entry0_sat_l(x,i,F)∧rd_entry0_sat_l(y,j,F)∧kpair0_sat_l(p,i,j)⟫

theorem vp_ready_pair_value_delta {n} (w R f g F κ D z : Term n) :
    (vp_ready_pair_value_m w R f g F κ D z).IsDelta0 :=
  .existsMem _ (.existsMem _ (.conj (kpair0_delta_l ..) (.existsMem _ (.existsMem _
    (.conj (gh_ready_pair_delta ..) (.existsMem _ (.existsMem _
      (.conj (rd_entry0_delta_l ..) (.conj (rd_entry0_delta_l ..) (kpair0_delta_l ..))))))))))

set_predicate VpReadyPullPairCmp / vp_ready_pull_pair_cmp_m (R D κ F z) in M satisfies vp_ready_pull_pair_cmp_read :=
  ⟪∃x∈R,∃y∈R,kpair0_sat_l(z,x,y)∧∃u∈D,∃v∈D,
    rd_entry0_sat_l(x,u,F)∧rd_entry0_sat_l(y,v,F)∧Oc_less_d(κ,u,v)⟫
theorem vp_ready_pull_pair_cmp_delta {n} (R D κ F z : Term n) :
    (vp_ready_pull_pair_cmp_m R D κ F z).IsDelta0 :=
  .existsMem _ (.existsMem _ (.conj (kpair0_delta_l ..) (.existsMem _ (.existsMem _
    (.conj (rd_entry0_delta_l ..) (.conj (rd_entry0_delta_l ..) (oc_less_delta_l ..)))))))

/-- At a Ready level every ambient binary relation on an ordinal
that admits its internal real-surjection is already present. No
cardinal-arithmetic bound on the canonical square order type is needed. -/
theorem vp_ready_all_ordinal_relations {w R A S U β κ F P : M.Domain}
    (real : Baire_d I w R) (ad : AD_d I)
    (seed : Seed (M:=M) A R S) (lim : M.IsLimitOrdinal β) (lev : Ja_d S β U)
    (su : M.mem S U) (ready : GhReadyAt S U su)
    (kU : M.mem κ U) (fU : M.mem F U) (ord : M.IsOrdinal κ)
    (fn : M.IsSetFunctionFromTo I F R κ) (fo : M.IsSetSurjectiveOnto I F R κ)
    (sub : ∀p,M.mem p P→∃i j,M.mem i κ∧M.mem j κ∧KPair_d M p i j) :
    M.mem P U := by
  have tr := ja_transitive_l S K₁ seed.transitive lev.2
  obtain ⟨rU,_,_,_,_⟩ := gh_basis_in_actual_ready Z real seed tr su ready
  have rud := plain_jensen_limit_rud Z lim lev
  obtain ⟨_,_,wU,_⟩ := gh_rud_closed_real_core Z real rud rU
  obtain ⟨f,g,idx⟩ := kc_index_exists_l Z real.1
  have fidx := tr R rU f ((real.2 f).mpr (fn0_function_l K idx.fst))
  have gidx := tr R rU g ((real.2 g).mpr (fn0_function_l K idx.snd))
  obtain ⟨D,dU,prod⟩ := rud.exists_l K .prod kU kU kU
  obtain ⟨Q,qU,pq⟩ := rud.exists_l K .prod rU dU rU
  let φ : Delta0UnarySchema 7 := {
    code := closedₛ vp_ready_pair_value_m (.bound 1) (.bound 2) (.bound 3) (.bound 4) (.bound 5)
      (.bound 6) (.bound 7) .newest
    delta0 := deltaₛ vp_ready_pair_value_delta .. }
  let ρ : Env M 7 := ⟨fun i=>[w,R,f,g,F,κ,D].get i,fun _=>w⟩
  obtain ⟨G,gU,read⟩ := plain_jensen_limit_separation Z lim seed.transitive lev qU φ ρ
    (Fin.cases wU (Fin.cases rU (Fin.cases fidx (Fin.cases gidx (Fin.cases fU (Fin.cases kU (Fin.cases dU (fun i=>i.elim0))))))))
  have row z : M.mem z G↔M.mem z Q∧VpReadyPairValue w R f g F κ D z := by
    rw [read]
    simp only [schema_read,φ]
    rw [vp_ready_pair_value_read Z.1];rfl
  have edge r p : Rd_entry_d r p G↔M.mem r R∧M.mem p D∧
    ∃x,M.mem x R∧∃y,M.mem y R∧GhCodePair w f g x y r∧
      ∃i,M.mem i κ∧∃j,M.mem j κ∧Rd_entry_d x i F∧Rd_entry_d y j F∧KPair_d M p i j := by
    constructor
    · rintro ⟨v,vrp,vg⟩
      obtain ⟨_,r',rr,p',pd,pair,rbody⟩ := (row v).mp vg
      obtain ⟨rfl,rfl⟩ := kpair_injective_l M vrp pair
      exact ⟨rr,pd,rbody⟩
    · rintro ⟨rr,pd,rb⟩
      obtain ⟨v,vrp⟩ := I.total r p
      exact ⟨v,vrp,(row v).mpr ⟨(pq v).mpr ⟨r,p,rr,pd,vrp⟩,r,rr,p,pd,vrp,rb⟩⟩
  let rf t (tr : M.mem t R) := fn0_of_function_l K ((real.2 t).mp tr)
  have val r (rr : M.mem r R) p q (rp : Rd_entry_d r p G) (rq : Rd_entry_d r q G) : p=q := by
    obtain ⟨_,_,x,xr,y,yr,xy,i,ik,j,jk,xi,yj,pair⟩ := (edge r p).mp rp
    obtain ⟨_,_,a,ar,b,br,ab,h,hk,k,kk,ah,bk',pair'⟩ := (edge r q).mp rq
    obtain ⟨rfl,rfl⟩ := gh_codePair_inj Z idx (rf x xr) (rf y yr) (rf a ar) (rf b br) xy ab
    obtain rfl := fn.1.2 _ _ _ xi ah
    obtain rfl := fn.1.2 _ _ _ yj bk'
    exact kpair_unique_l M Z.1 pair pair'
  have total r (rr : M.mem r R) : ∃p,M.mem p D∧Rd_entry_d r p G := by
    obtain ⟨x,xr,y,yr,xy⟩ := gh_ready_pair_onto Z real idx rr
    obtain ⟨i,ik,xi⟩ := fn.2.2 x xr
    obtain ⟨j,jk,yj⟩ := fn.2.2 y yr
    obtain ⟨p,pij⟩ := I.total i j
    have pd := (prod p).mpr ⟨i,j,ik,jk,pij⟩
    exact ⟨p,pd,(edge r p).mpr ⟨rr,pd,x,xr,y,yr,xy,i,ik,j,jk,xi,yj,pij⟩⟩
  have gf : M.IsSetFunctionFromTo I G R D := by
    refine ⟨⟨?_,?_⟩,?_,total⟩
    · intro z zg
      obtain ⟨_,r,_,p,_,pair,_⟩ := (row z).mp zg
      exact ⟨r,p,pair⟩
    · intro r p q rp rq
      exact val r ((edge r p).mp rp).1 p q rp rq
    · intro r
      exact ⟨fun rr=>by obtain ⟨p,_,rp⟩ := total r rr;exact ⟨p,rp⟩,
        fun ⟨p,rp⟩=>((edge r p).mp rp).1⟩
  have go : M.IsSetSurjectiveOnto I G R D := by
    intro p pd
    obtain ⟨i,j,ik,jk,pair⟩ := (prod p).mp pd
    obtain ⟨x,xr,xi⟩ := fo i ik
    obtain ⟨y,yr,yj⟩ := fo j jk
    obtain ⟨r,xy⟩ := gh_codePair_exists Z real.1 idx (rf x xr) (rf y yr)
    have rr := (real.2 r).mpr (fn0_function_l K xy.1)
    exact ⟨r,rr,(edge r p).mpr ⟨rr,pd,x,xr,y,yr,xy,i,ik,j,jk,xi,yj,pair⟩⟩
  have prod' p : M.mem p D↔∃i,M.mem i κ∧∃j,M.mem j κ∧I.Codes p i j := by
    refine (prod p).trans ?_
    exact ⟨fun ⟨i,j,ik,jk,pij⟩=>⟨i,ik,j,jk,pij⟩,fun ⟨i,ik,j,jk,pij⟩=>⟨i,j,ik,jk,pij⟩⟩
  obtain ⟨η,H,cert⟩ := oc_square_exists_l Z ord prod'
  have et := cert.2.2.1
  have hf := fn0_function_l K cert.2.2.2.1
  have ho := cert.2.2.2.2.1
  obtain ⟨L,lo,hc,_⟩ := cert.collapse_l Z
  have lw := lo.isSetCodedWellOrder Z ord
  have hi := hc.isSetInjective Z I lw
  obtain ⟨N,nf,nread⟩ := ZF.exists_compositionFunction Z I gf hf
  have no : M.IsSetSurjectiveOnto I N R η := fun j je=>by
    obtain ⟨p,pd,pj⟩ := ho j je
    obtain ⟨r,rr,rp⟩ := go p pd
    exact ⟨r,rr,(nread r j).mpr ⟨rr,p,rp,pj⟩⟩
  obtain ⟨V,vU,vp⟩ := rud.exists_l K .prod rU rU rU
  let ψ : Delta0UnarySchema 4 := {
    code := closedₛ vp_ready_pull_pair_cmp_m (.bound 1) (.bound 2) (.bound 3) (.bound 4) .newest
    delta0 := deltaₛ vp_ready_pull_pair_cmp_delta .. }
  let σ : Env M 4 := ⟨fun i=>[R,D,κ,G].get i,fun _=>R⟩
  obtain ⟨C,cU,cr⟩ := plain_jensen_limit_separation Z lim seed.transitive lev vU ψ σ
    (Fin.cases rU (Fin.cases dU (Fin.cases kU (Fin.cases gU (fun i=>i.elim0)))))
  have sat z : M.mem z C↔M.mem z V∧VpReadyPullPairCmp R D κ G z := by
    rw [cr];simp only [schema_read,ψ];rw [vp_ready_pull_pair_cmp_read Z.1];rfl
  have comp x y (xr : M.mem x R) (yr : M.mem y R) :
      Rd_entry_d x y C↔GhRankLt (M:=M) η N x y := by
    constructor
    · rintro ⟨z,xy,zc⟩
      obtain ⟨_,x',_,y',_,xy',u,ud,v,vd,xu,yv,lt⟩ := (sat z).mp zc
      obtain ⟨rfl,rfl⟩ := kpair_injective_l M xy xy'
      obtain ⟨i,ie,ui⟩ := hf.2.2 u ud
      obtain ⟨j,je,vj⟩ := hf.2.2 v vd
      have uv := (cert.2.2.2.2.2 u ud v vd i ie j je ui vj).mp lt
      exact ⟨i,ie,(nread x i).mpr ⟨xr,u,xu,ui⟩,j,je,(nread y j).mpr ⟨yr,v,yv,vj⟩,
        uv⟩
    · rintro ⟨i,ie,xi,j,je,yj,ij⟩
      obtain ⟨_,u,xu,ui⟩ := (nread x i).mp xi
      obtain ⟨_,v,yv,vj⟩ := (nread y j).mp yj
      have ud := gf.output_mem_of_pairMember xu
      have vd := gf.output_mem_of_pairMember yv
      have uv := (cert.2.2.2.2.2 u ud v vd i ie j je ui vj).mpr ij
      obtain ⟨z,xy⟩ := I.total x y
      exact ⟨z,xy,(sat z).mpr ⟨(vp z).mpr ⟨x,y,xr,yr,xy⟩,x,xr,y,yr,xy,u,ud,v,vd,xu,yv,
        uv⟩⟩
  have same x y u v i j (xu : Rd_entry_d x u G) (yv : Rd_entry_d y v G)
      (xi : Rd_entry_d x i N) (yj : Rd_entry_d y j N) : u=v↔i=j := by
    obtain ⟨_,u',xu',ui⟩ := (nread x i).mp xi
    obtain ⟨_,v',yv',vj⟩ := (nread y j).mp yj
    obtain rfl := gf.1.2 _ _ _ xu' xu
    obtain rfl := gf.1.2 _ _ _ yv' yv
    exact ⟨fun e=>hf.1.2 _ _ _ ui (e.symm ▸ vj),fun e=>hi _ _ _ ui (e.symm ▸ vj)⟩
  exact vp_ready_all_fiber_subsets Z real ad seed lim lev su ready dU gU cU gf go et nf no same comp
    (fun p pp=> (prod p).mpr (sub p pp |>.elim fun i h=>h.elim fun j ⟨ik,jk,pij⟩=>⟨i,j,ik,jk,pij⟩))

#print axioms vp_ready_all_ordinal_relations
end UltimateL.RouteCol


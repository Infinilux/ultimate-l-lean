import UltimateL_WoodinGHLarsonFairWitnesses
import YesMetaZFC.SetTheory.Card.FiniteImage
import YesMetaZFC.SetTheory.Card.FiniteOrdinal
import YesMetaZFC.SetTheory.OrdinalChoice

/-! Simultaneously bound all the witnesses needed by one actual
finite prefix, including prefixes of nonstandard internal length.
No external finite induction over a host list and no model Choice. -/
namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory
open Definitional.Project InnerModel Internal Descriptive
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K

set_predicate GhLarsonNameWindow / ghLarsonNameWindow_m (G τ x y i m) in M :=
  ⟪∀ a, rd_entry0_sat_l(i,a,x) →
    ∃ k ∈ m, ∃ r ∈ G, rd_entry0_sat_l(k,r,y) ∧ GhLarsonNamePair(τ,r,i,a)⟫

set_predicate GhLarsonDenseWindow / ghLarsonDenseWindow_m (G B y i m) in M :=
  ⟪∀ j D, rd_entry0_sat_l(i,j,y) → rd_entry0_sat_l(j,D,B) →
    ∃ k ∈ m, ∃ r ∈ G, rd_entry0_sat_l(k,r,y) ∧ r ∈ D⟫

set_predicate GhLarsonDirectedWindow / ghLarsonDirectedWindow_m (G L y i j m) in M :=
  ⟪∀ p ∈ G, ∀ q ∈ G, rd_entry0_sat_l(i,p,y) → rd_entry0_sat_l(j,q,y) →
    ∃ k ∈ m, ∃ r ∈ G, rd_entry0_sat_l(k,r,y) ∧ rd_entry0_sat_l(r,p,L) ∧ rd_entry0_sat_l(r,q,L)⟫

set_predicate GhLarsonJobWindow / ghLarsonJobWindow_m (G L B τ x y i j m) in M :=
  ⟪GhLarsonNameWindow(G,τ,x,y,i,m) ∧ GhLarsonDenseWindow(G,B,y,i,m) ∧
    GhLarsonDirectedWindow(G,L,y,i,j,m)⟫

private set_predicate GhLarsonBoundRow / ghLarsonBoundRow_m (w G L B τ x y p m) in M :=
  ⟪m ∈ w ∧ ∃ i j, kpair0_sat_l(p,i,j) ∧ GhLarsonJobWindow(G,L,B,τ,x,y,i,j,m)⟫

include Z in
private theorem larson_cap_two {w a b : M.Domain} (hw : M.IsOmega w)
    (aw : M.mem a w) (bw : M.mem b w) :
    ∃ m, M.mem m w ∧ M.mem a m ∧ M.mem b m := by
  obtain ⟨b',b'w,late⟩ := gh_larson_later_than_two Z hw aw bw
  obtain ⟨m,sm,mw⟩ := hw.1.2 b' b'w
  exact ⟨m,mw,late m mw sm.predecessor_mem⟩

private theorem larson_window_weaken {G L B τ x y i j a b : M.Domain}
    (sub : M.MemberSubset a b) (ok : GhLarsonJobWindow G L B τ x y i j a) :
    GhLarsonJobWindow G L B τ x y i j b := by
  obtain ⟨name,dense,dir⟩ := ok
  refine ⟨?_,?_,?_⟩
  · intro q iq
    obtain ⟨k,ka,rest⟩ := name q iq
    exact ⟨k,sub k ka,rest⟩
  · intro p R ip pr
    obtain ⟨k,ka,rest⟩ := dense p R ip pr
    exact ⟨k,sub k ka,rest⟩
  · intro p pg q qg ip jq
    obtain ⟨k,ka,rest⟩ := dir p pg q qg ip jq
    exact ⟨k,sub k ka,rest⟩

include Z in
private theorem larson_one_job_bound {w D G L B τ x y i j : M.Domain}
    (hw : M.IsOmega w) (xf : M.IsSetFunctionFromTo J x w w)
    (yf : M.IsSetFunctionFromTo J y w D) (bf : M.IsSetFunction J B)
    (fair : GhLarsonFairWitnesses w G L B τ x y) (iw : M.mem i w) (jw : M.mem j w) :
    ∃ m, M.mem m w ∧ GhLarsonJobWindow G L B τ x y i j m := by
  classical
  obtain ⟨a,_,ia⟩ := xf.2.2 i iw
  obtain ⟨u,_,iu⟩ := yf.2.2 i iw
  obtain ⟨v,_,jv⟩ := yf.2.2 j jw
  obtain ⟨k,kw,r,rg,kr,ra⟩ := fair.nameAt i a ia
  obtain ⟨l,lw,dense⟩ : ∃ l, M.mem l w ∧ ∀ m, M.mem l m → GhLarsonDenseWindow G B y i m := by
    by_cases hit : ∃ R, Rd_entry_d u R B
    · obtain ⟨R,uR⟩ := hit
      obtain ⟨l,lw,p,pg,lp,pR⟩ := fair.denseAt i u R iu uR
      refine ⟨l,lw,fun m lm q S iq qs => ?_⟩
      have eq := yf.1.2 i q u iq iu
      have RS := bf.2 u R S uR (eq ▸ qs)
      exact ⟨l,lm,p,pg,lp,RS ▸ pR⟩
    · exact ⟨k,kw,fun _ _ q R iq qr =>
        (hit ⟨R,yf.1.2 i q u iq iu ▸ qr⟩).elim⟩
  obtain ⟨d,dw,dir⟩ : ∃ d, M.mem d w ∧ ∀ m, M.mem d m → GhLarsonDirectedWindow G L y i j m := by
    by_cases hit : M.mem u G ∧ M.mem v G
    · obtain ⟨d,dw,p,pg,dp,pu,pv⟩ := fair.directedAt i j u v iu jv hit.1 hit.2
      refine ⟨d,dw,fun m dm u' gu v' gv iu' jv' => ?_⟩
      have uu := yf.1.2 i u u' iu iu'
      have vv := yf.1.2 j v v' jv jv'
      exact ⟨d,dm,p,pg,dp,uu ▸ pu,vv ▸ pv⟩
    · exact ⟨k,kw,fun _ _ u' gu v' gv iu' jv' =>
        (hit ⟨yf.1.2 i u' u iu' iu ▸ gu,yf.1.2 j v' v jv' jv ▸ gv⟩).elim⟩
  obtain ⟨c,cw,kc,lc⟩ := larson_cap_two Z hw kw lw
  obtain ⟨m,mw,cm,dm⟩ := larson_cap_two Z hw cw dw
  have om := (hw.isOrdinal K).mem mw
  refine ⟨m,mw,?_,dense m (om.transitive c cm l lc),dir m dm⟩
  intro a' ia'
  exact ⟨k,om.transitive c cm k kc,r,rg,kr,xf.1.2 i a a' ia ia' ▸ ra⟩

set_option maxHeartbeats 1200000 in
include Z in
/-- Form the actual minimum-bound table on n × n in N. Its finite
image in ω is bounded in one internal natural number. -/
theorem gh_larson_simultaneous_finite_job_bound {w D G L B τ x y n : M.Domain}
    (hw : M.IsOmega w) (nw : M.mem n w)
    (xf : M.IsSetFunctionFromTo J x w w) (yf : M.IsSetFunctionFromTo J y w D)
    (bf : M.IsSetFunction J B) (fair : GhLarsonFairWitnesses w G L B τ x y) :
    ∃ m, M.mem m w ∧ M.MemberSubset n m ∧
      (∃ k, M.mem k m ∧ ∃ p, M.mem p G ∧ Rd_entry_d k p y) ∧
      ∀ i j, M.mem i n → M.mem j n → GhLarsonJobWindow G L B τ x y i j m := by
  have ow := hw.isOrdinal K
  obtain ⟨PP,pp⟩ := ZF.exists_cartesianProduct Z J n n
  have small : Finite_d J w n :=
    ⟨n,nw,ZF.exists_inclusionInjection Z J (fun _ h => h)⟩
  have ppFinite := ZF.finite_product_l J Z hw small small pp
  let ρ : Env M 7 := ⟨fun i => [w,G,L,B,τ,x,y].get i,fun _ => w⟩
  let φ : BinarySchema 7 :=
    ⟨closedₛ ghLarsonBoundRow_m (.bound 2) (.bound 3) (.bound 4) (.bound 5)
      (.bound 6) (.bound 7) (.bound 8) (.bound 1) .newest⟩
  have read p m : φ.denote ρ p m ↔ GhLarsonBoundRow w G L B τ x y p m := by
    simp only [φ,schema_eval,ghLarsonBoundRow_sat_l Z.1]
    rfl
  obtain ⟨F,ff,cert⟩ := ZF.ordinal_uniformize_l Z φ ρ ow
    (D:=PP) (fun p pP => by
      obtain ⟨i,in',j,jn,pij⟩ := (pp p).mp pP
      obtain ⟨m,mw,ok⟩ := larson_one_job_bound Z hw xf yf bf fair
        (ow.transitive n nw i in') (ow.transitive n nw j jn)
      exact ⟨m,(read p m).mpr ⟨mw,i,j,pij,ok⟩⟩)
    (fun p m _ h => ((read p m).mp h).1)
  obtainₛ V,image := ⟪k ∈ w | ∃ p ∈ PP, rd_entry0_sat_l(p,k,F)⟫
  have f := fn0_function_l K ff
  have fv : M.IsSetFunctionFromTo J F PP V := by
    refine ⟨f.1,f.2.1,fun p pP => ?_⟩
    obtain ⟨k,kw,pk⟩ := f.2.2 p pP
    exact ⟨k,(image k).mpr ⟨kw,p,pP,pk⟩,pk⟩
  have vfin := ZF.finite_image_l J Z hw ppFinite fv
    (fun k kv => let ⟨_,p,pP,pk⟩ := (image k).mp kv; ⟨p,pP,pk⟩)
  obtain ⟨b,bw,Vb⟩ := ZF.finite_nat_bound_l J Z hw vfin (fun k kv => ((image k).mp kv).1)
  obtain ⟨v,vw,p,pg,vp⟩ := fair.nonempty
  obtain ⟨c,cw,bc,vc⟩ := larson_cap_two Z hw bw vw
  obtain ⟨m,mw,cm,nm⟩ := larson_cap_two Z hw cw nw
  have om := ow.mem mw
  refine ⟨m,mw,om.transitive.memberSubset nm,⟨v,om.transitive c cm v vc,p,pg,vp⟩,?_⟩
  intro i j in' jn
  obtain ⟨r,rij⟩ := J.total i j
  have rP := (pp r).mpr ⟨i,in',j,jn,rij⟩
  obtain ⟨k,kV,rk⟩ := fv.2.2 r rP
  obtain ⟨_,i',j',rij',ok⟩ := (read r k).mp (cert r k rk)
  obtain ⟨e,f'⟩ := J.injective rij' rij
  have km := om.transitive c cm k ((ow.mem cw).transitive b bc k (Vb k kV))
  exact larson_window_weaken (om.transitive.memberSubset km) (f' ▸ e ▸ ok)

#print axioms gh_larson_simultaneous_finite_job_bound
end UltimateL.Intro.RankMarker

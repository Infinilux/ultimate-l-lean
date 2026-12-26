import UBEffectiveBadReflect
import UBEffectiveBoundedHCDown
namespace UltimateL.HODSeat.RelativeDegree.Vopenka.Strong.Effective
open YesMetaZFC.SetTheory Definitional.Project InnerModel InnerModel.Relative Descriptive Internal Pmax LargeCardinal FilterZF
open UltimateL.Intro UltimateL.Intro.RankMarker UltimateL.Intro.Wadge UltimateL.Intro.WeakCollapse
open UltimateL.RouteCol UltimateL.Sealing UltimateL.Sealing.Reduction UltimateL.Intro.Remark44.Bounded
open UltimateL.HODSeat.RelativeDegree.Vopenka UltimateL.HODSeat.RelativeDegree
open YesMetaZFC.Model.Forcing.Internal
variable {M:Structure.{0}} (Z:M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K
set_option maxHeartbeats 3500000
set_option maxRecDepth 5000

include Z in
theorem eff_bad_witness_at {w H F N L T c y x t M0:M.Domain}(AC:M.Models ZFC)
    (hw:M.IsOmega w)(tr:M.TransitiveSet H)(rud:Rd_closed_d H)(hc:M.CardinalLessOrEqual J H w)
    (wh:M.mem w H)(prod:M.IsCartesianProduct J L w w)(np:Npair_d J w N)
    (pair:Kq_pair_word_d w L N w y x t)(branch:Branch_d F T t)
    (bad:¬VpRudLe w H c y)
    (mt:M.TransitiveSet M0)(mc:M.CardinalLessOrEqual J M0 w)
    {η δ ν κ V U P Q:M.Domain}
    (le:M.IsLimitOrdinal η)(ld:M.IsLimitOrdinal δ)(we:M.mem w η)
    (vr:V_d J η V)(ur:V_d J δ U)(pr:V_d J ν P)(qr:V_d J κ Q)
    (hv:M.mem H V)(mv:M.mem M0 V)(vu:M.mem V U)(up:M.mem U P)(pq:M.mem P Q):
    ∃B V,M.TransitiveSet B∧M.CardinalLessOrEqual J B w∧M.MemberSubset M0 B∧
      M.MemberSubset B Q∧M.mem V B∧EffBadSpec w H F N L T c V:=by
  obtain ⟨yf,xf,tf,_⟩:=(kq_pair_word_iff_l Z prod np).mp pair
  obtain ⟨S,C,A,G,T0,k,seed,yc,wa,wc,st,ct,TU,tc,cert,_,_⟩:=
    eff_ranked_hull_witness Z AC hw tr hc le ld we vr ur hv vu yf (vp_rud_le_refl Z hw (T:=H) (x:=y))
  have lev:Rd_iter_d S w C:=⟨T0,A,G,cert,wa,wc⟩
  have nc:¬M.mem c C:=fun cy=>bad ⟨S,C,seed,lev,cy⟩
  obtain ⟨p,ps,ex⟩:=eff_seed_exact_complete Z tr
    (eff_function_subset Z rud (tr w wh) (tr w wh) (fn0_function_l K yf)) seed
  have hT:=gh_counted_subset Z hw cert.trans tc (fun _ h=>h)
  have hy:=actual_real_hc_zf Z hw yf
  have hx:=actual_real_hc_zf Z hw xf
  have ht:=actual_real_hc_zf Z hw tf
  have hM:=gh_counted_subset Z hw mt mc (fun _ h=>h)
  obtain ⟨V1,vt1,vc1,all1⟩:=eff_finite_enclosure Z hw (fun i:Fin 5=>[M0,T0,y,x,t].get i)
    (Fin.cases hM (Fin.cases hT (Fin.cases hy (Fin.cases hx (Fin.cases ht fun i=>i.elim0)))))
  have wV:=ZF.v_ordinal_mem_l J Z vr we
  have realV a (f:Fn0_d w w a):M.mem a V:=v_relation_mem_l J vr le wV (fun p pp=>by
    obtain ⟨i,j,pair⟩:=(fn0_function_l K f).1.1 p pp
    have ij:Rd_entry_d i j a:=⟨p,pair,pp⟩
    exact ⟨i,(f.bound_l ij).1,j,(f.bound_l ij).2,pair⟩)
  have vP:M.mem V P:=v_transitive_l J pr U up V vu
  have mP:M.mem M0 P:=v_transitive_l J pr V vP M0 mv
  have tP:M.mem T0 P:=v_subset_mem_l J pr up TU
  obtainₛ V0,v0:=⟪a∈V1 | a∈P⟫
  have vt:M.TransitiveSet V0:=fun a av z za=>(v0 z).mpr ⟨vt1 a ((v0 a).mp av).1 z za,
    v_transitive_l J pr a ((v0 a).mp av).2 z za⟩
  obtain ⟨f,fi⟩:=ZF.exists_inclusionInjection Z J (fun a av=>((v0 a).mp av).1)
  obtain ⟨g,gi⟩:=vc1
  have vc:=ZF.exists_compositionInjection Z J fi gi
  have all:∀i:Fin 5,M.mem ([M0,T0,y,x,t].get i) V0:=fun i=>(v0 _).mpr ⟨all1 i,
    Fin.cases mP (Fin.cases tP (Fin.cases (v_transitive_l J pr V vP y (realV y yf))
      (Fin.cases (v_transitive_l J pr V vP x (realV x xf)) (Fin.cases (v_transitive_l J pr V vP t (realV t tf)) fun j=>j.elim0)))) i⟩
  obtain ⟨B,br⟩:=KP.exists_insert K V0 V0
  have bt:M.TransitiveSet B:=fun a ab z za=>(br z).mpr (.inl (((br a).mp ab).elim (fun av=>vt a av z za) (fun eq=>eq ▸ za)))
  have bc:=ZF.countable_insert_l J Z hw vc br
  have sub:M.MemberSubset M0 B:=fun a am=>(br a).mpr (.inl (vt M0 (all 0) a am))
  let v:Fin 9→M.Domain:=fun i=>[T0,G,A,C,p,S,t,x,y].get i
  have inside:∀i,M.mem (v i) V0:=Fin.cases (all 1)
    (Fin.cases (vt T0 (all 1) G cert.graph)
    (Fin.cases (vt T0 (all 1) A cert.domain)
    (Fin.cases (vt T0 (all 1) C ct)
    (Fin.cases (vt S (vt T0 (all 1) S st) p ps)
    (Fin.cases (vt T0 (all 1) S st)
    (Fin.cases (all 4) (Fin.cases (all 3) (Fin.cases (all 2) fun i=>i.elim0))))))))
  have vQ:M.mem V0 Q:=v_subset_mem_l J qr pq (fun a av=>((v0 a).mp av).2)
  have bQ:M.MemberSubset B Q:=fun a ab=>((br a).mp ab).elim
    (v_transitive_l J qr V0 vQ a) (fun eq=>eq.symm ▸ vQ)
  exact ⟨B,V0,bt,bc,sub,bQ,(br V0).mpr (.inr rfl),v,inside,⟨pair,branch,ex,wa,wc,nc⟩,cert⟩

#print axioms eff_bad_witness_at
end UltimateL.HODSeat.RelativeDegree.Vopenka.Strong.Effective

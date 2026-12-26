import ColumnActualGenericMap
import YesMetaZFC.Model.Forcing.Ground.CheckPool
namespace UltimateL.RouteCol
open YesMetaZFC.SetTheory Definitional.Project InnerModel InnerModel.Relative Descriptive Internal Pmax LargeCardinal FilterZF
open YesMetaZFC.Model.Forcing.Internal UltimateL.Sealing
open UltimateL.Intro UltimateL.Intro.RankMarker
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K

include Z in
theorem actual_check_valuation {P H b S R V F a t v : M.Domain}
    (hb : M.mem b H) (supp : Supp_d M P S)
    (edges : Nv_edges_d H S R) (val : Wc_map_d S R V F)
    (check : Check_d M b a t) (ts : M.mem t S) (tv : Rd_entry_d t v F) : v=a := by
  obtain ⟨U,au,tr⟩ := ZF.mem_hull_l M Z J a
  obtainₛ D,dr := ⟪x ∈ U | ∃ q ∈ S, ∃ y,check_sat_l(b,x,q) ∧ rd_entry0_sat_l(q,y,F) ∧ y ≠ x⟫
  have no : ∀ x,¬ M.mem x D := by
    intro x xd
    obtain ⟨z,zd,min⟩ := KP.mem_minimal_exists_d K ⟨x,xd⟩
    obtain ⟨zu,q,qs,y,qc,qy,bad⟩ := (dr z).mp zd
    apply bad
    apply Z.1.eq_of_same_members y z
    intro u
    constructor
    · intro uy
      have uv := val.transitive y (val.function.bound_l qy).2 u uy
      obtain ⟨p,ps,pr,pu⟩ := (val.equation q qs y (val.function.bound_l qy).2 qy u uv).mp uy
      obtain ⟨_,_,c,ch,pc⟩ := (edges.read p q).mp pr
      obtain ⟨rfl,x,xz,xc⟩ := (check_entry_l M Z.1 (check_ind_l M Z) (KP.exists_pair K) qc p c).mp pc
      have same : u=x := Classical.byContradiction (fun ne=>min x ((dr x).mpr
        ⟨tr z zu x xz,p,ps,u,xc,pu,ne⟩) xz)
      exact same.symm ▸ xz
    · intro uz
      obtain ⟨p,pc⟩ := check_child_l M qc uz
      have pq := (check_entry_l M Z.1 (check_ind_l M Z) (KP.exists_pair K) qc p b).mpr ⟨rfl,u,uz,pc⟩
      have ps := (supp_entry_l M supp qs pq).1
      have pr := (edges.read p q).mpr ⟨ps,qs,b,hb,pq⟩
      obtain ⟨w,wv,pw⟩ := val.function.2.1 p ps
      have same : w=u := Classical.byContradiction (fun ne=>min u ((dr u).mpr
        ⟨tr z zu u uz,p,ps,w,pc,pw,ne⟩) uz)
      exact (val.equation q qs y (val.function.bound_l qy).2 qy u (same ▸ wv)).mpr
        ⟨p,ps,pr,same ▸ pw⟩
  exact Classical.byContradiction fun bad=>no a ((dr a).mpr ⟨au,t,ts,v,check,tv,bad⟩)

variable {N : Structure.{0}} (W : N.Models ZF) (e : FullMap N M)
include Z W in
theorem checked_name_matches_ground {P T b : N.Domain} {H : M.Domain}
    (O : Cond_order_d N P T b) (hH : M.MemberSubset H (e.map P))
    (gen : Generic_d N P T b (fun p=>M.mem (e.map p) H)) (hb : M.mem (e.map b) H)
    (j : FullMap (extension_l N W P T b (fun p=>M.mem (e.map p) H)) M)
    (law : ∀ x,ActualQValue W e P T b H x (j.map x))
    {a t : N.Domain} {x : (extension_l N W P T b (fun p=>M.mem (e.map p) H)).Domain}
    (cs : Check_d N b a t) (tx : Qval_d N P T b (fun p=>M.mem (e.map p) H) t x) :
    j.map x=e.map a := by
  obtain ⟨S,ts,supp⟩ := qval_name_l tx
  obtain ⟨R,V,F,edges,ev⟩ := nv_eval_exists_l Z H (e.map S)
  obtain ⟨u,_,tu⟩ := ev.function.2.1 (e.map t) (e.mem.mpr ts)
  have h := actual_check_valuation Z hb
    ((image_supp_l (ZF.modelsKP W) Z.1 e.map e.inj e.full).mp supp) edges ev
    (image_check_l e.map e.inj e.full (ZF.modelsKP W) Z.1 cs) (e.mem.mpr ts) tu
  exact ((actual_qvalue_eq_iff W Z e O hH gen (law x) ⟨t,S,R,V,F,tx,ts,supp,edges,ev,tu⟩).mpr rfl).trans h
#print axioms actual_check_valuation
#print axioms checked_name_matches_ground
end UltimateL.RouteCol

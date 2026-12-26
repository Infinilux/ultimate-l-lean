import ColumnZhuCanonicalCF
namespace UltimateL.HODSeat.RelativeDegree.Vopenka.Strong
open YesMetaZFC.SetTheory Definitional.Project InnerModel Internal Descriptive LargeCardinal FilterZF Ideal
open UltimateL.Intro UltimateL.Intro.RankMarker UltimateL.Intro.Wadge UltimateL.Intro.WeakCollapse
open UltimateL.Intro.Remark44.Bounded UltimateL.Sealing.Reduction InnerModel.Relative Pmax
open YesMetaZFC.Model.Forcing.Internal UltimateL.Sealing
open UltimateL.HODSeat.RelativeDegree
open UltimateL.HODSeat.RelativeDegree.Vopenka
open UltimateL.RouteCol
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "J" => kp_pair_l (ZF.modelsKP Z)
local_alias "K" => ZF.modelsKP Z
set_option maxHeartbeats 4000000

include Z in
theorem vp_canon_cf_read {S A w D B I Kc cf : M.Domain}
    (g : VpRelativeCodeGraph Z S A w D B I Kc cf) : VpCanonCF Z S A w D I cf := by
  refine ⟨B,Kc,g.1.1,g.2.1,g.1.2,fun d dd c=>?_⟩
  constructor
  · intro dc
    obtain ⟨T,seed⟩ := seed_exists Z S d
    obtain ⟨v,b,y,ev,db,ey,h⟩ := g.2.2 d c dc T seed
    exact ⟨b.val,db,T,seed,b,v,y,rfl,ev,ey,h⟩
  · rintro ⟨b,db,h⟩
    obtain ⟨c',_,dc'⟩ := g.2.1.2.2 d dd
    obtain ⟨T,seed⟩ := seed_exists Z S d
    obtain ⟨v,b',y,ev,db',ey,h'⟩ := g.2.2 d c' dc' T seed
    have eq := g.1.1.1.2 d b'.val b db' db
    exact vp_canon_local_code_unique Z ⟨T,seed,b',v,y,eq,ev,ey,h'⟩ h ▸ dc'

include Z in
theorem vp_canon_cf_unique {S A w D I cf I' cf' : M.Domain}
    (h : VpCanonCF Z S A w D I cf) (h' : VpCanonCF Z S A w D I' cf') :
    I=I' ∧ cf=cf' := by
  obtain ⟨B,Kc,ifn,cfn,ir,cr⟩ := h
  obtain ⟨B',Kc',ifn',cfn',ir',cr'⟩ := h'
  have ei : I=I' := by
    apply ifn.1.1.eq_of_pairMember_iff Z.1 ifn'.1.1
    intro d b
    constructor
    · intro db
      obtain ⟨b',_,db'⟩ := ifn'.2.2 d (ifn.input_mem_of_pairMember db)
      exact Z.1.eq_of_same_members b' b (fun y=>(ir' d b' db' y).trans (ir d b db y).symm) ▸ db'
    · intro db
      obtain ⟨b',_,db'⟩ := ifn.2.2 d (ifn'.input_mem_of_pairMember db)
      exact Z.1.eq_of_same_members b' b (fun y=>(ir d b' db' y).trans (ir' d b db y).symm) ▸ db'
  subst I'
  refine ⟨rfl,?_⟩
  apply cfn.1.1.eq_of_pairMember_iff Z.1 cfn'.1.1
  intro d c
  exact ⟨fun dc=>(cr' d (cfn.input_mem_of_pairMember dc) c).mpr ((cr d (cfn.input_mem_of_pairMember dc) c).mp dc),
    fun dc=>(cr d (cfn'.input_mem_of_pairMember dc) c).mpr ((cr' d (cfn'.input_mem_of_pairMember dc) c).mp dc)⟩

set_predicate VpCanonRows / vpCanonRows_m (w cf D V t0 t1 t2 t3 t4 t5 Kd H G) in M using Z.1,J :=
  ⟪Formula.satisfies_isCartesianProduct_iff(Kd,w,w) ∧ Formula.satisfies_isCartesianProduct_iff(H,w,Kd) ∧
    ∃ B,Formula.satisfies_isFunctionFromTo_iff(G,H,B) ∧
      ∀ key row t k,rd_entry0_sat_l(key,row,G) → kpair0_sat_l(key,t,k) →
        VpCodeRow(cf,D,V,t,k,t0,t1,t2,t3,t4,t5,row)⟫

include Z in
theorem vp_canon_rows_unique {w cf D V t0 t1 t2 t3 t4 t5 Kd H G Kd' H' G' : M.Domain}
    (h : VpCanonRows Z w cf D V t0 t1 t2 t3 t4 t5 Kd H G)
    (h' : VpCanonRows Z w cf D V t0 t1 t2 t3 t4 t5 Kd' H' G') :
    Kd=Kd' ∧ H=H' ∧ G=G' := by
  obtain ⟨kp,hp,B,gf,read⟩ := h
  obtain ⟨kp',hp',B',gf',read'⟩ := h'
  have ek := Z.1.eq_of_same_members Kd Kd' fun p=>(kp p).trans (kp' p).symm
  subst Kd'
  have eh := Z.1.eq_of_same_members H H' fun p=>(hp p).trans (hp' p).symm
  subst H'
  refine ⟨rfl,rfl,?_⟩
  apply gf.1.1.eq_of_pairMember_iff Z.1 gf'.1.1
  intro key row
  constructor
  · intro kr
    have kh := gf.input_mem_of_pairMember kr
    obtain ⟨t,tw,k,kk,tk⟩ := (hp key).mp kh
    obtain ⟨row',_,kr'⟩ := gf'.2.2 key kh
    have eq := Z.1.eq_of_same_members row' row fun x=>(read' key row' t k kr' tk x).trans (read key row t k kr tk x).symm
    exact eq ▸ kr'
  · intro kr'
    have kh := gf'.input_mem_of_pairMember kr'
    obtain ⟨t,tw,k,kk,tk⟩ := (hp key).mp kh
    obtain ⟨row',_,kr⟩ := gf.2.2 key kh
    have eq := Z.1.eq_of_same_members row' row fun x=>(read key row' t k kr tk x).trans (read' key row t k kr' tk x).symm
    exact eq ▸ kr

#print axioms vp_canon_cf_read
#print axioms vp_canon_cf_unique
#print axioms vp_canon_rows_unique
end UltimateL.HODSeat.RelativeDegree.Vopenka.Strong


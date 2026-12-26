import ColumnZhuCollectProbes
import UltimateL_WoodinSteelTagImage
namespace UltimateL.RouteCol
open YesMetaZFC.SetTheory Definitional.Project InnerModel Internal Descriptive LargeCardinal Stationary
open YesMetaZFC.Model.Forcing.Internal UltimateL.Sealing UltimateL.Sealing.Measure UltimateL.Intro.WeakCollapse
open UltimateL.Intro.WeakCollapse.OrdinaryMeasures UltimateL.Intro
universe u
variable {M:Structure.{u}} (C:M.Models ZFC)
local_alias "Z"=>ZFC.models_zf_l C
local_alias "I"=>kp_pair_l (ZF.modelsKP Z)
set_option maxHeartbeats 5500000

/-- One actual lam-complementing pair with alphabet lam from the
actual bounded query probes. Every positive/negative old tree has
the same ground signs. The tags separate all family members and the
second-coordinate reindexing is literally preserved by checked maps. -/
theorem vp_zhu_bounded_probe_union {w R A lam:M.Domain}
    (real:Baire_d I w R) (inf:M.IsInfiniteCardinal I w lam)
    (cnt:∃ l:Nat→M.Domain,Function.Surjective l)
    (source:∀ α,M.mem α lam→∃ κ,M.mem α κ∧M.mem κ lam∧M.IsUncountableCardinal I w κ∧
      ∃ P Q,Fseq_space_d I w κ P∧Cond_order_d M P Q P∧
        (∀ a b,Entry_d M a b Q↔M.mem a P∧M.mem b P∧M.MemberSubset b a)∧
      ∃ μ B G T S,M.mem μ lam∧M.IsOrdinal μ∧GroundPair Z w R A μ B G T S∧
        QComplements (M:=M) P Q w B G T S):
    ∃ Y F T S,GroundPair Z w R A lam Y F T S∧
      ∀ B Q,M.CardinalLess I B lam→Cond_order_d M B Q B→QComplements (M:=M) B Q w Y F T S := by
  obtain ⟨Y,prod⟩:=ZF.exists_cartesianProduct Z I w lam
  obtain ⟨F,space⟩:=ZF.fseq_space_exists_l I Z real.1 Y
  obtain ⟨U,V,usize,vsize,upos,vneg,cover⟩:=vp_zhu_collect_probes C real.1 inf.1.1 prod space cnt source
  obtain ⟨Ulab,UY,UF,UT,Uprod,Upair,Uspace,Utree,Uread⟩:=
    steel_sum_from_old_family Z real.1 prod space (fun t ht=>(upos t ht).1)
  obtain ⟨Vlab,VY,VF,VS,Vprod,Vpair,Vspace,Vtree,Vread⟩:=
    steel_sum_from_old_family Z real.1 prod space (fun t ht=>(vneg t ht).1)
  obtain ⟨id,idi⟩:=ZF.exists_identityBijection Z I lam
  have lamSize : M.CardinalLessOrEqual I lam lam:=⟨id,idi.1⟩
  obtain ⟨iu,uiu⟩:=ZF.infinite_product_l I Z real.1 inf usize lamSize Uprod
  obtain ⟨iv,viv⟩:=ZF.infinite_product_l I Z real.1 inf vsize lamSize Vprod
  obtain ⟨u,uc⟩:=exists_coord_inj Z Upair prod uiu
  obtain ⟨v,vc⟩:=exists_coord_inj Z Vpair prod viv
  obtain ⟨T,tp,tnodes,_⟩:=recode_tree_of_inj Z real.1 uc Uspace space Utree
  obtain ⟨S,tn,snodes,_⟩:=recode_tree_of_inj Z real.1 vc Vspace space Vtree
  have pos {E:Structure.{u}} (ZE:E.Models ZF) (e:FullMap M E) (x:E.Domain) :
      Tp_projection_d (kp_pair_l (ZF.modelsKP ZE)) (e.map w) (e.map w) (e.map Y) (e.map F) (e.map T) x↔
        ∃ t,M.mem t U∧Tp_projection_d (kp_pair_l (ZF.modelsKP ZE)) (e.map w) (e.map w) (e.map Y) (e.map F) (e.map t) x :=
    (recode_projection_image Z ZE e real.1 uc Uspace space Utree tnodes x).trans
      (Uread ZE e.map e.inj e.full (image_omega_kp_l e.map e.inj e.full Z (ZF.modelsKP ZE) real.1) x)
  have neg {E:Structure.{u}} (ZE:E.Models ZF) (e:FullMap M E) (x:E.Domain) :
      Tp_projection_d (kp_pair_l (ZF.modelsKP ZE)) (e.map w) (e.map w) (e.map Y) (e.map F) (e.map S) x↔
        ∃ t,M.mem t V∧Tp_projection_d (kp_pair_l (ZF.modelsKP ZE)) (e.map w) (e.map w) (e.map Y) (e.map F) (e.map t) x :=
    (recode_projection_image Z ZE e real.1 vc Vspace space Vtree snodes x).trans
      (Vread ZE e.map e.inj e.full (image_omega_kp_l e.map e.inj e.full Z (ZF.modelsKP ZE) real.1) x)
  let identity:FullMap M M:=⟨fun x=>x,fun _ _ h=>h,fun a y=>⟨fun h=>⟨y,h,rfl⟩,fun ⟨z,h,e⟩=>e ▸ h⟩⟩
  obtain ⟨a,_,aw⟩:=real.1.1.1
  obtain ⟨j₀,ji₀⟩:=inf.2
  obtain ⟨a₀,a₀l,_⟩:=ji₀.1.2.2 a aw
  obtain ⟨_,_,_,T₀,S₀,_,_,_,_,_,_,tu,sv,_⟩:=cover a₀ a₀l
  have pair:GroundPair Z w R A lam Y F T S :=⟨real,prod,space,tp,tn,fun x rx=>by
    have px:=pos Z identity x
    have nx:=neg Z identity x
    change Tp_projection_d I w w Y F T x↔∃ t,M.mem t U∧Tp_projection_d I w w Y F t x at px
    change Tp_projection_d I w w Y F S x↔∃ t,M.mem t V∧Tp_projection_d I w w Y F t x at nx
    refine ⟨px.trans ⟨?_,fun h=>⟨T₀,tu,((upos T₀ tu).2 x rx).mpr h⟩⟩,
      nx.trans ⟨?_,fun h=>⟨S₀,sv,((vneg S₀ sv).2 x rx).mpr h⟩⟩⟩
    · rintro ⟨t,ht,hit⟩
      exact ((upos t ht).2 x rx).mp hit
    · rintro ⟨t,ht,hit⟩
      exact ((vneg t ht).2 x rx).mp hit⟩
  refine ⟨Y,F,T,S,pair,?_⟩
  intro B Q small O
  obtain ⟨α,al₀,j,bij⟩:=ZF.ordinal_small_bound_l I Z inf.1.1 small
  obtain ⟨κ,P,L,t,s,ακ,κl,card,ps,OP,order,ht,hs,comp⟩:=cover α al₀
  obtain ⟨j',ji'⟩:=ZF.exists_inclusionInjection Z I (card.1.1.transitive.memberSubset ακ)
  have size:=ZF.exists_compositionInjection Z I bij ji'
  have cov:=force_cover_of_collapse C cnt O real.1 card size ps OP order prod space (upos t ht).1 (vneg s hs).1
    (force_cover_of_complement Z OP ((qComplements_iff P L w Y F t s).mp comp))
  apply (qComplements_iff B Q w Y F T S).mpr
  apply force_complement C O pair
  intro b hb _
  let fields:Fin 5→M.Domain:=fun i=>[w,Y,F,T,S].get i
  obtain ⟨τ,ck⟩:=Classical.axiomOfChoice (fun i=>(zf_check_l M Z hb (fields i)).imp fun _ h=>h.1)
  refine ⟨τ,ck,forces_countable C O cnt cr_tree_total_m cr_tree_total_m_freeClosed τ
    (fun i=>check_name_l M (check_range_l M Z) hb (ck i)) hb ?_⟩
  intro G gen gb ξ values
  let ZE:=preserves_zf_l O Z gen
  obtain ⟨j,checks,jf,ji⟩:=check_map_l O Z gen gb
  let em:FullMap M (extension_l M Z B Q B G):=⟨j,ji,jf⟩
  have ground x:=(gval_check_map_l O Z gen gb j checks x (j x)).mpr rfl
  have total:=Cr_force_cover_d.truth_l C cov O gen j ground
  have same n:ξ.bound n=j (fields n):=qval_unique_l (values n) (checks _ _ (ck n))
  have eq:ξ.bound=fun n=>[j w,j Y,j F,j T,j S].get n :=
    funext (Fin.cases (same 0) (Fin.cases (same 1) (Fin.cases (same 2) (Fin.cases (same 3) (Fin.cases (same 4) (fun n=>n.elim0))))))
  apply (cr_tree_total_sat_l ZE ξ).mpr
  change Cr_tree_total_d ZE ξ.bound
  rw [eq]
  intro x rx
  exact (total x rx).imp (fun h=>(pos ZE em x).mpr ⟨t,ht,h⟩) (fun h=>(neg ZE em x).mpr ⟨s,hs,h⟩)

#print axioms vp_zhu_bounded_probe_union
end UltimateL.RouteCol

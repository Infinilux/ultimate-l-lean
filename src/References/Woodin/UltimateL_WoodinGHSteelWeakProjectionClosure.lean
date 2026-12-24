import UltimateL_WoodinGHSteelAnyTowerCover
import UltimateL_WoodinGHSteelShiftedMeasureTree
import YesMetaZFC.SetTheory.LargeCardinal.Demand.MeasureProjectionForcing

/-! The weak version of the nontrivial operation in DMT §2.6:
negated real projection. Both old-sign witnesses and the new
high-completeness presentation are actual trees in one ground. -/
namespace UltimateL.Intro.WeakCollapse.ReflectingMeasures
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel Internal Descriptive LargeCardinal Stationary
open UltimateL.Sealing UltimateL.Sealing.Measure
universe u
variable {M : Structure.{u}} (C : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l C
local_alias "I" => kp_pair_l (ZF.modelsKP Z)
local_alias "K" => ZF.modelsKP Z

structure SteelWeakRows (w κ X Q F T U : M.Domain) : Prop where
  pair : M.IsCartesianProduct I Q w X
  words : Fseq_space_d I w Q F
  tree : Tree_d F T
  small : M.CardinalLessOrEqual I U w
  pool : Rq_complete_pool_d w X κ U
  exactness : ∀ x, Fn0_d w w x →
    (Tp_projection_d I w w Q F T x ↔ Td_measured_projection_d w X Q T U x)

def SteelWeakCofinal (w L : M.Domain) (h : M.Domain → Prop) : Prop :=
  ∀ η, M.mem η L → ∃ κ X Q F T U, M.mem η κ ∧ M.mem κ L ∧
    SteelWeakRows C w κ X Q F T U ∧
    ∀ x, Fn0_d w w x → (Tp_projection_d I w w Q F T x ↔ h x)

include C in
theorem steel_weak_rows_from_data {w η δ Q H T : M.Domain}
    (hw : M.IsOmega w) (od : M.IsOrdinal δ)
    (pair : M.IsCartesianProduct I Q w δ) (hs : Fseq_space_d I w Q H)
    (tree : Tree_d H T) (weak : WeakData Z w η δ Q H T) :
    ∃ κ Q₀ F S U, M.mem η κ ∧ M.mem κ δ ∧ SteelWeakRows C w κ κ Q₀ F S U ∧
      ∀ x, Fn0_d w w x → (Tp_projection_d I w w Q₀ F S x ↔ Tp_projection_d I w w Q H T x) := by
  obtain ⟨κ,Q₀,F,S,U,ηk,kδ,⟨q₀,fs,cut⟩,small,pool,exact⟩ := weak
  have qsub : M.MemberSubset Q₀ Q := by
    intro z zz
    obtain ⟨a,aw,b,bk,pair'⟩ := (q₀ z).mp zz
    exact (pair z).mpr ⟨a,aw,b,od.transitive κ kδ b bk,pair'⟩
  have fsub : M.MemberSubset F H := by
    intro z zz
    obtain ⟨n,nw,f⟩ := (fs z).mp zz
    exact (hs z).mpr ⟨n,nw,f.mono_target_l I qsub⟩
  have sTree : Tree_d F S := ⟨fun a as' => ((cut a).mp as').1,fun a as' b bf ab =>
    (cut b).mpr ⟨bf,tree.2 a ((cut _).mp as').2 b (fsub _ bf) ab⟩⟩
  have push {x} (h : Tp_projection_d I w w Q₀ F S x) : Tp_projection_d I w w Q H T x := by
    obtain ⟨b,bf,bb,bx⟩ := h
    have bf' := bf.mono_target_l I qsub
    refine ⟨b,bf',(tree_branch_l I Z hw hs bf').mpr (fun n nw => ?_),bx⟩
    obtain ⟨a,as',ab⟩ := (tree_branch_l I Z hw fs bf).mp bb n nw
    exact ⟨a,((cut a).mp as').2,ab⟩
  have pull x fx (h : Tp_projection_d I w w Q H T x) :
      Tp_projection_d I w w Q₀ F S x :=
    (show Td_measured_projection_d w κ Q₀ S U x from (exact x fx).mp h).branch_l Z C hw q₀ fs fx
  exact ⟨κ,Q₀,F,S,U,ηk,kδ,⟨q₀,fs,sTree,small,pool,fun x fx =>
    ⟨fun h => (exact x fx).mp (push h),fun h => h.branch_l Z C hw q₀ fs fx⟩⟩,
    fun x fx => ⟨push,pull x fx⟩⟩

include C in
private theorem steel_old_pair_join {w X Q F T Λ Q₁ H S : M.Domain} (hw : M.IsOmega w)
    (pair : M.IsCartesianProduct I Q w X) (fs : Fseq_space_d I w Q F)
    (tree : Tree_d F T) (pair₁ : M.IsCartesianProduct I Q₁ w Λ) (hs : Fseq_space_d I w Q₁ H)
    (tree₁ : Tree_d H S) :
    ∃ Γ Y W A B, M.IsCartesianProduct I Y w Γ ∧ Fseq_space_d I w Y W ∧
      Tree_d W A ∧ Tree_d W B ∧ (∃ a, M.mem a Γ) ∧
      ∀ {N : Structure.{u}} (ZN : N.Models ZF) (e : FullMap M N), ∀ x,
        (Tp_projection_d (kp_pair_l (ZF.modelsKP ZN)) (e.map w) (e.map w) (e.map Y) (e.map W) (e.map A) x ↔
          Tp_projection_d (kp_pair_l (ZF.modelsKP ZN)) (e.map w) (e.map w) (e.map Q) (e.map F) (e.map T) x) ∧
        (Tp_projection_d (kp_pair_l (ZF.modelsKP ZN)) (e.map w) (e.map w) (e.map Y) (e.map W) (e.map B) x ↔
          Tp_projection_d (kp_pair_l (ZF.modelsKP ZN)) (e.map w) (e.map w) (e.map Q₁) (e.map H) (e.map S) x) := by
  obtainₛ C₀,both := ⟪X ∪ Λ⟫
  obtainₛ Γ,all := ⟪C₀ ∪ w⟫
  obtain ⟨i,ijf⟩ := ZF.exists_inclusionInjection Z I (source:=X) (target:=Γ)
    (fun x xx => (all x).mpr (.inl ((both x).mpr (.inl xx))))
  obtain ⟨j,jjf⟩ := ZF.exists_inclusionInjection Z I (source:=Λ) (target:=Γ)
    (fun x xx => (all x).mpr (.inl ((both x).mpr (.inr xx))))
  obtainₛ Y,yp := ⟪w × Γ⟫ using I
  obtain ⟨W,ws⟩ := ZF.fseq_space_exists_l I Z hw Y
  obtain ⟨a,ha⟩ := exists_coord_inj Z pair yp ijf
  obtain ⟨b,hb⟩ := exists_coord_inj Z pair₁ yp jjf
  obtain ⟨A,Ta,Acode,_⟩ := recode_tree_of_inj Z hw ha fs ws tree
  obtain ⟨B,Tb,Bcode,_⟩ := recode_tree_of_inj Z hw hb hs ws tree₁
  obtain ⟨z,_,zw⟩ := hw.1.1
  exact ⟨Γ,Y,W,A,B,yp,ws,Ta,Tb,⟨z,(all z).mpr (.inr zw)⟩,fun ZN e x =>
    ⟨recode_projection_image Z ZN e hw ha fs ws tree Acode x,
      recode_projection_image Z ZN e hw hb hs ws tree₁ Bcode x⟩⟩

include C in
set_option maxHeartbeats 3000000 in
theorem steel_weak_neg_exists_at
    {w η δ V P U X Q F T MPool κ W τ Dig B Pwr μ : M.Domain}
    (hw : M.IsOmega w) (wd : Woodin_d I δ)
    (rank : V_d I δ V) (car : Ct_carrier_d I w V P)
    (ord : ∀ a b, Entry_d M a b U ↔ M.mem a P ∧ M.mem b P ∧ Ft_le_d (M:=M) a b)
    (count : ∃ f : Nat → M.Domain, Function.Surjective f)
    (ηδ : M.mem η δ) (digits : Npair_d I w Dig) (src : SteelWeakRows C w κ X Q F T MPool)
    (names : M.IsCartesianProduct I B w P) (pn : M.IsPowerSetOf Pwr B)
    (ps : M.CardinalLessOrEqual I Pwr μ) (mκ : M.mem μ κ)
    (pw : M.IsPowerSetOf W w) (ws : M.CardinalLessOrEqual I W τ)
    (oκ : M.IsOrdinal κ) (wκ : M.mem w κ) (τκ : M.mem τ κ) :
    ∃ k X' Q' F' S U', M.mem η k ∧ M.mem k δ ∧ SteelWeakRows C w k X' Q' F' S U' ∧
      ∀ x, Fn0_d w w x → (Tp_projection_d I w w Q' F' S x ↔
        ¬ ∃ y r, Fn0_d w w y ∧ Rp_d I Dig x y r ∧ Tp_projection_d I w w Q F T r) := by
  obtain ⟨C₀,R,Y,j,H,P₀,D,labels,hs,pull,pt,small,pool,truth⟩ := rq_real_projection_l Z C
    hw src.pair digits src.words src.tree src.small src.pool src.exactness
  obtain ⟨Λ,Y₁,H₁,T₁,pair₁,hs₁,tt,negative,force⟩ := rq_bounded_complement_l C
    hw labels.new hs pt small pw ws oκ wκ τκ pool truth
  obtain ⟨Γ,Q₀,F₀,A,S,q₀,fs₀,aTree,st,ne,joined⟩ :=
    steel_old_pair_join C hw labels.new hs pt pair₁ hs₁ tt
  have sep : Separated Z w Q₀ F₀ A S := fun x fx a s =>
    (negative x fx).mp ((joined Z (FullMap.identity M) x).2.mp s)
      ((joined Z (FullMap.identity M) x).1.mp a)
  let O := ct_order_l Z car ord
  obtain ⟨enum,onto⟩ := count
  have cov : Cr_force_cover_d (M:=M) P U w Q₀ F₀ A S := by
    intro p pp pP
    let args : Fin 5 → M.Domain := fun i => [w,Q₀,F₀,A,S].get i
    obtain ⟨f,chk⟩ := Classical.axiomOfChoice (fun i =>
      (zf_check_l M Z pp (args i)).imp fun _ h => h.1)
    refine ⟨f,chk,forces_countable_l O Z enum onto cr_tree_total_m cr_tree_total_m_freeClosed
      ⟨f,fun _ => p⟩ (fun i => check_name_l M (check_range_l M Z) pp (chk i)) pp pP ?_⟩
    intro G g gp ρ val
    let ZE := preserves_zf_l O Z g
    obtain ⟨e,ck,ef,ei⟩ := check_map_l O Z g gp
    obtain ⟨_,_,all⟩ := force O g e gp ei ef ck mκ names pn ps
    have same i : ρ.bound i = e (args i) := qval_unique_l (val i) (ck _ _ (chk i))
    have eq : ρ.bound = fun i => [e w,e Q₀,e F₀,e A,e S].get i :=
      funext (Fin.cases (same 0) (Fin.cases (same 1) (Fin.cases (same 2)
        (Fin.cases (same 3) (Fin.cases (same 4) (fun i => i.elim0))))))
    apply (cr_tree_total_sat_l ZE ρ).mpr
    rw [eq]
    intro x fx
    by_cases yes : Tp_projection_d (kp_pair_l (ZF.modelsKP ZE)) (e w) (e w) (e Y) (e H) (e P₀) x
    · exact .inl ((joined ZE ⟨e,ei,ef⟩ x).1.mpr yes)
    · exact .inr ((joined ZE ⟨e,ei,ef⟩ x).2.mpr ((all x fx).2.mpr yes))
  obtain ⟨Y',H',A',S',qp,hs',_,st',sep',cov',eq⟩ := steel_prune_countable_tower_cover C
    hw wd rank car ord q₀ fs₀ aTree st ne sep cov ⟨enum,onto⟩
  have sd := (woodin_weak_pair_of_tower_cover C wd hw ηδ qp hs' sep' rank car ord cov').2
  obtain ⟨_,_,_,_,reg,_,_,_⟩ := wd
  obtain ⟨k,Q',F',S'',U',ηk,kδ,sr,re⟩ :=
    steel_weak_rows_from_data C hw reg.isCardinal.1 qp hs' st' sd
  refine ⟨k,k,Q',F',S'',U',ηk,kδ,sr,fun x fx => ?_⟩
  exact (re x fx).trans (((eq x fx).2).trans (((joined Z (FullMap.identity M) x).2).trans
    ((negative x fx).trans (not_congr (labels.projection_l Z hw src.words hs pull fx)))))

include C in
private theorem steel_budget_join {L a b : M.Domain} (oL : M.IsOrdinal L)
    (aL : M.mem a L) (bL : M.mem b L) :
    ∃ c, M.mem c L ∧ M.MemberSubset a c ∧ M.MemberSubset b c := by
  rcases KP.ordinal_trichotomy_l K (oL.mem aL) (oL.mem bL) with rfl | ab | ba
  · exact ⟨a,aL,fun _ h => h,fun _ h => h⟩
  · exact ⟨b,bL,(oL.mem bL).transitive.memberSubset ab,fun _ h => h⟩
  · exact ⟨a,aL,fun _ h => h,(oL.mem aL).transitive.memberSubset ba⟩

include C in
private theorem steel_member_above_subset {κ L a c : M.Domain} (oL : M.IsOrdinal L)
    (aL : M.mem a L) (cL : M.mem c L) (kL : M.mem κ L) (ck : M.mem c κ)
    (sub : M.MemberSubset a c) : M.mem a κ := by
  rcases KP.ordinal_trichotomy_l K (oL.mem aL) (oL.mem cL) with rfl | ac | ca
  · exact ck
  · exact (oL.mem kL).transitive c ck a ac
  · exact (KP.mem_irrefl_d K c (sub _ ca)).elim

include C in
theorem steel_weak_not_exists_cofinal {w L Dig : M.Domain} (hw : M.IsOmega w)
    (lim : M.IsLimitOrdinal L) (large : ∀ η, M.mem η L → ∃ δ, M.mem δ L ∧ M.mem η δ ∧ Woodin_d I δ)
    (strong : M.IsStrongLimitCardinal I L)
    (count : ∃ f : Nat → M.Domain, Function.Surjective f)
    (digits : Npair_d I w Dig) {h : M.Domain → Prop}
    (src : SteelWeakCofinal C w L h) :
    SteelWeakCofinal C w L (fun x => ¬∃ y r, Fn0_d w w y ∧ Rp_d I Dig x y r ∧ h r) := by
  intro η ηL
  obtain ⟨δ,dL,ηd,wd⟩ := large η ηL
  have wd' := wd
  obtain ⟨w',_,hw',wdw,reg,sld,_,_⟩ := wd'
  have eq := hw'.eq_l Z.1 hw
  subst w'
  have wL := lim.1.transitive δ dL w wdw
  obtain ⟨V,rV⟩ := ZF.v_exists_l I Z reg.isCardinal.1
  obtain ⟨P,U,car,ord,O,_⟩ := ct_rank_exists_l C hw reg.isLimitOrdinal rV
  obtain ⟨f,fe⟩ := ZFC.inaccessible_enumeration_l I C hw wdw reg sld rV
  obtainₛ f',fi := ⟪invₛ(f)⟫ via fe
  obtain ⟨k,ki⟩ := ZF.exists_inclusionInjection Z I (fun p pp => ((car p).mp pp).1.1)
  have ps := ZF.exists_compositionInjection Z I ki fi.1
  have smallW := ZF.exists_inclusionInjection Z I (reg.isCardinal.1.transitive.memberSubset wdw)
  have inf : M.IsInfiniteCardinal I w δ := ⟨reg.isCardinal,smallW⟩
  obtainₛ B,wp := ⟪w × P⟫ using I
  obtainₛ Pwr,pn := ⟪𝒫(B)⟫
  obtainₛ W,pw := ⟪𝒫(w)⟫
  obtain ⟨μ,mL,ms⟩ := ZF.strong_power_bound_l I Z strong dL
    (ZF.infinite_product_l I Z hw inf smallW ps wp) pn
  obtain ⟨τ,tL,ts⟩ := ZF.strong_power_bound_l I Z strong dL smallW pw
  obtain ⟨c,cL,mc,tc⟩ := steel_budget_join C lim.1 mL tL
  obtain ⟨b,bL,cb,db⟩ := steel_budget_join C lim.1 cL dL
  obtain ⟨κ,X,Q,F,T,MPool,bk,kL,repr,read⟩ := src b bL
  have mκ := steel_member_above_subset C lim.1 mL bL kL bk (fun a ah => cb _ (mc a ah))
  have τκ := steel_member_above_subset C lim.1 tL bL kL bk (fun a ah => cb _ (tc a ah))
  have wκ := steel_member_above_subset C lim.1 wL bL kL bk
    (fun a ah => db _ ((reg.isCardinal.1.transitive.memberSubset wdw) a ah))
  obtain ⟨k,X',Q',F',S,U',ηk,kδ,sr,tr⟩ := steel_weak_neg_exists_at C hw wd rV car ord count ηd digits repr
    wp pn ms mκ pw ts (lim.1.mem kL) wκ τκ
  refine ⟨k,X',Q',F',S,U',ηk,lim.1.transitive δ dL k kδ,sr,fun x fx => (tr x fx).trans (not_congr ?_)⟩
  refine exists_congr fun y => exists_congr fun r => and_congr_right fun fy => and_congr_right fun rp => ?_
  obtain ⟨r',rf,rr⟩ := rp_exists_l I Z digits (fn0_function_l K fx) (fn0_function_l K fy)
  have eqr := rp_unique_l I Z.1 rr rp
  exact read r (eqr ▸ fn0_of_function_l K rf)

include C in
theorem steel_weak_cofinal_of_native {w R L A : M.Domain}
    (lim : M.IsLimitOrdinal L) (strong : M.IsStrongLimitCardinal I L) (wL : M.mem w L)
    (large : ∀ η, M.mem η L → ∃ δ, M.mem δ L ∧ M.mem η δ ∧ Woodin_d I δ)
    (real : Baire_d I w R) (native : SteelMeasuredBelow (M:=M) w R L A) :
    SteelWeakCofinal C w L (fun x => M.mem x A) := by
  have hw := real.1
  obtainₛ W,wp := ⟪w × w⟫ using I
  obtainₛ P,pow := ⟪𝒫(W)⟫
  have wi := ZF.omega_cardinal_l I Z hw
  obtain ⟨f,ff⟩ := ZF.exists_identityBijection Z I w
  have ww : M.CardinalLessOrEqual I w w := ⟨f,ff.1⟩
  have inf : M.IsInfiniteCardinal I w w := ⟨wi,ww⟩
  have size := ZF.infinite_product_l I Z hw inf ww ww wp
  obtain ⟨μ,mL,pμ⟩ := ZF.strong_power_bound_l I Z strong wL size pow
  have rp : M.MemberSubset R P := by
    intro x xr
    apply (pow x).mpr
    intro p px
    have fn := (real.2 x).mp xr
    obtain ⟨i,v,iv⟩ := fn.1.1 p px
    exact (wp p).mpr ⟨i,fn.input_mem_of_pairMember ⟨p,iv,px⟩,v,fn.output_mem_of_pairMember ⟨p,iv,px⟩,iv⟩
  obtain ⟨j,ji⟩ := ZF.exists_inclusionInjection Z I rp
  obtain ⟨h,hi⟩ := pμ
  have rμ := ZF.exists_compositionInjection Z I ji hi
  obtain ⟨b,bL,mb,wb⟩ := steel_budget_join C lim.1 mL wL
  obtain ⟨g,gi⟩ := ZF.exists_inclusionInjection Z I mb
  obtain ⟨j₀,ji₀⟩ := rμ
  have rB := ZF.exists_compositionInjection Z I ji₀ gi
  obtainₛ J,prod := ⟪R × w⟫ using I
  intro η ηL
  obtain ⟨c,cL,ec,bc⟩ := steel_budget_join C lim.1 ηL bL
  obtain ⟨κ,kL,ck,wd⟩ := large c cL
  obtain ⟨_,_,_,_,reg,_,_⟩ := wd
  have wc := fun a ah => bc _ (wb a ah)
  have wκ := steel_member_above_subset C lim.1 wL cL kL ck wc
  have ηκ := steel_member_above_subset C lim.1 ηL cL kL ck ec
  have bκ := steel_member_above_subset C lim.1 bL cL kL ck bc
  have ok := lim.1.mem kL
  have sb := ok.transitive.memberSubset bκ
  obtain ⟨g,gi⟩ := ZF.exists_inclusionInjection Z I sb
  obtain ⟨j,ji⟩ := rB
  have rK := ZF.exists_compositionInjection Z I ji gi
  have wK := ZF.exists_inclusionInjection Z I (ok.transitive.memberSubset wκ)
  have ik : M.IsInfiniteCardinal I w κ := ⟨reg.isCardinal,wK⟩
  obtain ⟨jK,jiK⟩ := ZF.infinite_product_l I Z hw ik rK wK prod
  let d := (show Represents (M:=M) w R A κ from native.2 κ kL).toRQNodeData
  obtain ⟨Q,F,T,U,pair,words,tree,small,pool,measured,truth⟩ :=
    steel_measured_positive_of_representation C real d ok wκ prod jiK
  refine ⟨κ,d.X,Q,F,T,U,ηκ,kL,⟨pair,words,tree,small,pool.toCompletePool Z d ok,?_⟩,truth⟩
  intro x fx
  exact (truth x fx).trans (measured x fx)

#print axioms steel_weak_neg_exists_at
#print axioms steel_weak_not_exists_cofinal
#print axioms steel_weak_cofinal_of_native
end UltimateL.Intro.WeakCollapse.ReflectingMeasures

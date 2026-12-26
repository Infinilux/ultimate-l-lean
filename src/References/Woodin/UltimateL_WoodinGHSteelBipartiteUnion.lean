import UltimateL_WoodinGHSteelWeakUniformPair
import UltimateL_WoodinSteelTagImage
import UltimateL_WoodinGHSteelSmallRelabel

/-! Both signs of an internally bounded family can be assembled without
a single preassigned positive tree. Every branch retains the identity
of its constituent tree, also on genuinely new reals. -/
namespace UltimateL.Intro.WeakCollapse.ReflectingMeasures
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel Internal Descriptive LargeCardinal Stationary
open UltimateL.Sealing UltimateL.Sealing.Measure UltimateL.Intro.RankMarker
universe u
variable {M : Structure.{u}} (C : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l C
local_alias "K" => ZF.modelsKP Z
local_alias "I" => kp_pair_l K

set_predicate SteelPosFamily / steelPosFamily_m (w Q F A T) in M using Z, Z.1, I :=
  ⟪tree_sat_l(F,T) ∧ ∀ x, fn0_sat_l(w,w,x) →
    (tp_projection_sat_l(w,w,Q,F,T,x) ↔ x ∈ A)⟫

set_predicate SteelNegFamily / steelNegFamily_m (w Q F A T) in M using Z, Z.1, I :=
  ⟪tree_sat_l(F,T) ∧ ∀ x, fn0_sat_l(w,w,x) →
    (tp_projection_sat_l(w,w,Q,F,T,x) ↔ x ∉ A)⟫

include C in
theorem steel_bipartite_tagged_sum {w Γ Q F Cp Cn : M.Domain}
    (hw : M.IsOmega w) (qp : M.IsCartesianProduct I Q w Γ) (fs : Fseq_space_d I w Q F)
    (positive : ∀ T, M.mem T Cp → Tree_d F T) (negative : ∀ S, M.mem S Cn → Tree_d F S) :
    ∃ H Y W T S : M.Domain, M.IsOrdinal H ∧ M.IsCartesianProduct I Y w H ∧ Fseq_space_d I w Y W ∧
      Tree_d W T ∧ Tree_d W S ∧
      ∀ {N : Structure.{u}} (ZN : N.Models ZF) (e : FullMap M N), ∀ x,
        let J := kp_pair_l (ZF.modelsKP ZN)
        (Tp_projection_d J (e.map w) (e.map w) (e.map Y) (e.map W) (e.map T) x ↔
          ∃ t, M.mem t Cp ∧ Tp_projection_d J (e.map w) (e.map w) (e.map Q) (e.map F) (e.map t) x) ∧
        (Tp_projection_d J (e.map w) (e.map w) (e.map Y) (e.map W) (e.map S) x ↔
          ∃ s, M.mem s Cn ∧ Tp_projection_d J (e.map w) (e.map w) (e.map Q) (e.map F) (e.map s) x) := by
  obtain ⟨P,Y',F',T',_,yp,fsp,tt,rd⟩ := steel_sum_from_old_family.{u,u} Z hw qp fs positive
  obtain ⟨V,Y'',F'',S',_,yn,fsn,st,rn⟩ := steel_sum_from_old_family.{u,u} Z hw qp fs negative
  obtainₛ B,bc := ⟪P ∪ V⟫
  obtain ⟨H,Y,W,j,_,oh,hp,ws,jf,_⟩ :=
    exists_common_ordinal_alphabet C (P:=B) hw (hw.isOrdinal K)
  obtain ⟨h,hf⟩ := ZF.exists_inclusionInjection Z I (fun p pP => (bc p).mpr (.inl pP))
  obtain ⟨i,iF⟩ := ZF.exists_compositionInjection Z I hf jf
  obtain ⟨k,kf⟩ := ZF.exists_inclusionInjection Z I (fun p pV => (bc p).mpr (.inr pV))
  obtain ⟨l,lf⟩ := ZF.exists_compositionInjection Z I kf jf
  obtain ⟨i₀,e₀⟩ := exists_coord_inj Z yp hp iF
  obtain ⟨i₁,e₁⟩ := exists_coord_inj Z yn hp lf
  obtain ⟨T,tT,ct,_⟩ := recode_tree_of_inj Z hw e₀ fsp ws tt
  obtain ⟨S,sT,cs,_⟩ := recode_tree_of_inj Z hw e₁ fsn ws st
  refine ⟨H,Y,W,T,S,oh,hp,ws,tT,sT,fun ZN e x => ?_⟩
  have om := image_omega_kp_l e.map e.inj e.full Z (ZF.modelsKP ZN) hw
  exact ⟨(recode_projection_image Z ZN e hw e₀ fsp ws tt ct x).trans
      (rd ZN e.map e.inj e.full om x),
    (recode_projection_image Z ZN e hw e₁ fsn ws st cs x).trans
      (rn ZN e.map e.inj e.full om x)⟩

include C in
theorem steel_ground_pair_recode_bounded
    {w R A D Q F Γ V H T S : M.Domain}
    (qp : M.IsCartesianProduct I Q w D) (fs : Fseq_space_d I w Q F)
    (sub : M.MemberSubset Γ D) (pair : GroundPair Z w R A Γ V H T S) :
    ∃ T' S', SteelPosFamily C w Q F A T' ∧ SteelNegFamily C w Q F A S' ∧
      ∀ {N : Structure.{u}} (ZN : N.Models ZF) (e : FullMap M N), ∀ x,
        let J := kp_pair_l (ZF.modelsKP ZN)
        (Tp_projection_d J (e.map w) (e.map w) (e.map Q) (e.map F) (e.map T') x ↔
          Tp_projection_d J (e.map w) (e.map w) (e.map V) (e.map H) (e.map T) x) ∧
        (Tp_projection_d J (e.map w) (e.map w) (e.map Q) (e.map F) (e.map S') x ↔
          Tp_projection_d J (e.map w) (e.map w) (e.map V) (e.map H) (e.map S) x) := by
  obtain ⟨real,vp,ws,tt,ts,rd⟩ := pair
  obtain ⟨f,ff⟩ := ZF.exists_inclusionInjection Z I sub
  obtain ⟨g,gg⟩ := exists_coord_inj Z vp qp ff
  obtain ⟨T',a,ct,_⟩ := recode_tree_of_inj Z real.1 gg ws fs tt
  obtain ⟨S',b,cs,_⟩ := recode_tree_of_inj Z real.1 gg ws fs ts
  have read {N : Structure.{u}} (ZN : N.Models ZF) (e : FullMap M N) x :=
    And.intro (recode_projection_image Z ZN e real.1 gg ws fs tt ct x)
      (recode_projection_image Z ZN e real.1 gg ws fs ts cs x)
  exact ⟨T',S',⟨a,fun x fx => ((read Z (FullMap.identity M) x).1).trans (rd x fx).1⟩,
    ⟨b,fun x fx => ((read Z (FullMap.identity M) x).2).trans (rd x fx).2⟩,read⟩

include C in
/-- One ordinary ordinal pair covers every actual extension whose poset has a
bounded presentation with a complementary pair on the original payoff.
Components that fail coverage at a particular probe cannot introduce a
wrong sign, by the absolute disjointness of ground tree projections. -/
theorem steel_uniform_limit_pair_of_bounded_alphabets
    {w R L A D Λ : M.Domain}
    (count : ∃ f : Nat → M.Domain, Function.Surjective f)
    (oL : M.IsOrdinal L) (lp : M.IsCartesianProduct I Λ L L)
    {Γ₀ Y₀ F₀ T₀ S₀ : M.Domain} (base : GroundPair Z w R A Γ₀ Y₀ F₀ T₀ S₀)
    (baseD : M.MemberSubset Γ₀ D)
    (bounded : ∀ {P U ν : M.Domain}, M.mem ν L → M.MemberSubset P ν → M.MemberSubset U Λ →
      (∃ p, M.mem p P) → Cond_order_d M P U P →
      ∃ Γ Y F T S, M.MemberSubset Γ D ∧ GroundPair Z w R A Γ Y F T S ∧
        Cr_force_cover_d (M:=M) P U w Y F T S) :
    ∃ H Y W T S : M.Domain, M.IsOrdinal H ∧ GroundPair Z w R A H Y W T S ∧
      ∀ {P U ν : M.Domain}, M.mem ν L → M.CardinalLessOrEqual I P ν → Cond_order_d M P U P →
        Cr_force_cover_d (M:=M) P U w Y W T S := by
  have hw := base.1.1
  obtainₛ Q,qp := ⟪w × D⟫ using I
  obtain ⟨F,fs⟩ := ZF.fseq_space_exists_l I Z hw Q
  obtainₛ B,pow := ⟪𝒫(F)⟫
  obtainₛ P₀,pm := ⟪T ∈ B | SteelPosFamily(w,Q,F,A,T)⟫ using I
  obtainₛ N₀,nm := ⟪S ∈ B | SteelNegFamily(w,Q,F,A,S)⟫ using I
  have up T : M.mem T P₀ ↔ SteelPosFamily C w Q F A T :=
    (pm T).trans ⟨And.right,fun h => ⟨(pow T).mpr h.1.1,h⟩⟩
  have un S : M.mem S N₀ ↔ SteelNegFamily C w Q F A S :=
    (nm S).trans ⟨And.right,fun h => ⟨(pow S).mpr h.1.1,h⟩⟩
  obtain ⟨H,Y,W,T,S,oh,yp,ws,tt,ts,stable⟩ := steel_bipartite_tagged_sum C hw qp fs
    (fun x hx => ((up x).mp hx).1) (fun x hx => ((un x).mp hx).1)
  obtain ⟨T',S',a,b,_⟩ := steel_ground_pair_recode_bounded C qp fs baseD base
  have old : GroundPair Z w R A H Y W T S := by
    refine ⟨base.1,yp,ws,tt,ts,fun x fx => ?_⟩
    obtain ⟨p,n⟩ := stable Z (FullMap.identity M) x
    exact ⟨p.trans ⟨fun ⟨v,vp,h⟩ => (((up v).mp vp).2 x fx).mp h,
        fun h => ⟨T',(up T').mpr a,(a.2 x fx).mpr h⟩⟩,
      n.trans ⟨fun ⟨v,vp,h⟩ => (((un v).mp vp).2 x fx).mp h,
        fun h => ⟨S',(un S').mpr b,(b.2 x fx).mpr h⟩⟩⟩
  refine ⟨H,Y,W,T,S,oh,old,fun {P U ν} νL small O => ?_⟩
  apply steel_cover_from_generics C O count
  intro G g e ground
  obtain ⟨f,ff⟩ := small
  obtainₛ V,vp := ⟪ν × ν⟫ using I
  obtain ⟨P',U',G',pν,uV,O',g',_,same⟩ :=
    gh_steel_relabel_small_bounded Z O ff vp g
  have νL' := oL.transitive.memberSubset νL
  have uv : M.MemberSubset U' Λ := by
    intro z zu
    obtain ⟨x,xν,y,yν,code⟩ := (vp z).mp (uV z zu)
    exact (lp z).mpr ⟨x,νL' x xν,y,νL' y yν,code⟩
  let ZE := preserves_zf_l O Z g
  let ZN := preserves_zf_l O' Z g'
  obtain ⟨v,vG⟩ := g'.inhabited
  obtain ⟨k,ck,kf,ki⟩ := check_map_l O' Z g' vG
  let m : FullMap M (extension_l M Z P' U' P' G') := ⟨k,ki,kf⟩
  have gc z := (gval_check_map_l O' Z g' vG k ck z (k z)).mpr rfl
  obtain ⟨Γ,V₀,H₀,T₁,S₁,sub,pair,cov⟩ := bounded νL pν uv ⟨v,(g'.proper v vG).1⟩ O'
  obtain ⟨Tp,Tn,hp,hn,read⟩ := steel_ground_pair_recode_bounded C qp fs sub pair
  let args : Fin 5 → M.Domain := fun i => [w,Y,W,T,S].get i
  have total : Cr_tree_total_d ZN (fun i => k (args i)) := by
    intro x fx
    obtain ⟨p,n⟩ := stable ZN m x
    obtain ⟨pp,pn⟩ := read ZN m x
    rcases cov.truth_l C O' g' k gc x fx with t | s
    · exact .inl (p.mpr ⟨Tp,(up Tp).mpr hp,pp.mpr t⟩)
    · exact .inr (n.mpr ⟨Tn,(un Tn).mpr hn,pn.mpr s⟩)
  have image := (cr_tree_total_sat_l ZN (⟨fun i => k (args i),fun _ => k w⟩)).mpr total
  have equal := same.formula_l e.map k ground gc (fun z x y hx hy => hx.unique_l O' Z g' hy)
    cr_tree_total_m args w
  exact (cr_tree_total_sat_l ZE ⟨fun i => e.map (args i),fun _ => e.map w⟩).mp (equal.mpr image)

#print axioms steel_bipartite_tagged_sum
#print axioms steel_uniform_limit_pair_of_bounded_alphabets
end UltimateL.Intro.WeakCollapse.ReflectingMeasures

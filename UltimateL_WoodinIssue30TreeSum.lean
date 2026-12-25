import UltimateL_WoodinSteelSmallForcingUnion

/-!
# Issue 30: both local trees may vary

The single-positive-tree argument does not apply to a separate pair at
each degree of absoluteness.  Take BOTH tagged sums, and force coverage
of the resulting pair using whichever local pair covers this poset.
Ground agreement with the same A excludes even a new common real, via
the synchronized-tree rank already proved in `force_complement`.

The first lemma also exposes the two projection equations for arbitrary
checked images (all new reals included). The last lemma is internal
forcing, for arbitrary models of ZFC, not merely a statement about
external generics over a well-founded model.
-/
namespace UltimateL.Intro.WeakCollapse
open YesMetaZFC.SetTheory
open Definitional.Project InnerModel Internal Descriptive LargeCardinal Stationary
open YesMetaZFC.Model.Forcing.Internal
open UltimateL.Sealing UltimateL.Sealing.Measure
universe u v
variable {M : Structure.{u}} (C : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l C
local_alias "I" => kp_pair_l (ZF.modelsKP Z)

/-- Two independent sets of old trees, even with different ambient
alphabets. Both output trees use the very same ordinal alphabet.
The equations are exact, not just inclusions for old branches. -/
theorem issue30_twin_sum {w Γ Λ X Y F K L D : M.Domain}
    (hw : M.IsOmega w)
    (px : M.IsCartesianProduct I X w Γ) (ny : M.IsCartesianProduct I Y w Λ)
    (fx : Fseq_space_d I w X F) (fy : Fseq_space_d I w Y K)
    (lt : ∀ T, M.mem T L → Tree_d F T) (dt : ∀ S, M.mem S D → Tree_d K S) :
    ∃ H B G V W : M.Domain, M.IsOrdinal H ∧ M.IsCartesianProduct I B w H ∧
      Fseq_space_d I w B G ∧ Tree_d G V ∧ Tree_d G W ∧
      ∀ {N : Structure.{v}} (ZN : N.Models ZF) (e : FullMap M N),
        let J := kp_pair_l (ZF.modelsKP ZN)
        (∀ x, Tp_projection_d J (e.map w) (e.map w) (e.map B) (e.map G) (e.map V) x ↔
          ∃ T, M.mem T L ∧ Tp_projection_d J (e.map w) (e.map w) (e.map X) (e.map F) (e.map T) x) ∧
        (∀ x, Tp_projection_d J (e.map w) (e.map w) (e.map B) (e.map G) (e.map W) x ↔
          ∃ S, M.mem S D ∧ Tp_projection_d J (e.map w) (e.map w) (e.map Y) (e.map K) (e.map S) x) := by
  obtain ⟨P,X',F',V₀,_,xl,xw,tx,plus⟩ := steel_sum_from_old_family.{u,v} Z hw px fx lt
  obtain ⟨Q,Y',K',W₀,_,yl,yw,ty,minus⟩ := steel_sum_from_old_family.{u,v} Z hw ny fy dt
  obtain ⟨η,card,eq⟩ := ZFC.cardinal_rep_l I C P
  obtain ⟨f,bf⟩ := eq.symm Z I
  obtain ⟨H,B,G,_,_,ord,letters,words,neg,pos'⟩ :=
    exists_common_ordinal_alphabet C (P:=Q) hw card.1
  obtain ⟨_,pos⟩ := ZF.exists_compositionInjection Z I bf.1 pos'
  obtain ⟨_,liftX⟩ := exists_coord_inj Z xl letters pos
  obtain ⟨_,liftY⟩ := exists_coord_inj Z yl letters neg
  obtain ⟨V,tV,nV,_⟩ := recode_tree_of_inj Z hw liftX xw words tx
  obtain ⟨W,tW,nW,_⟩ := recode_tree_of_inj Z hw liftY yw words ty
  refine ⟨H,B,G,V,W,ord,letters,words,tV,tW,?_⟩
  intro N ZN e J
  have wn := image_omega_kp_l e.map e.inj e.full Z (ZF.modelsKP ZN) hw
  exact ⟨fun x => (recode_projection_image Z ZN e hw liftX xw words tx nV x).trans
      (plus ZN e.map e.inj e.full wn x),
    fun x => (recode_projection_image Z ZN e hw liftY yw words ty nW x).trans
      (minus ZN e.map e.inj e.full wn x)⟩

include C in
/-- Lift local coverage to bigger projection sets. The pointwise
implications must hold on new reals; ground inclusions would not do. -/
theorem issue30_force_cover_mono_countable {P U w Y F T S B K V W : M.Domain}
    (count : ∃ f : Nat → M.Domain, Function.Surjective f)
    (O : Cond_order_d M P U P) (cov : Cr_force_cover_d (M:=M) P U w Y F T S)
    (lift : ∀ {N : Structure.{u}} (ZN : N.Models ZF) (e : FullMap M N),
      let J := kp_pair_l (ZF.modelsKP ZN)
      (∀ x, Tp_projection_d J (e.map w) (e.map w) (e.map Y) (e.map F) (e.map T) x →
        Tp_projection_d J (e.map w) (e.map w) (e.map B) (e.map K) (e.map V) x) ∧
      (∀ x, Tp_projection_d J (e.map w) (e.map w) (e.map Y) (e.map F) (e.map S) x →
        Tp_projection_d J (e.map w) (e.map w) (e.map B) (e.map K) (e.map W) x)) :
    Cr_force_cover_d (M:=M) P U w B K V W := by
  intro b hb _
  let args : Fin 5 → M.Domain := fun i => [w,B,K,V,W].get i
  obtain ⟨τ,ck⟩ := Classical.axiomOfChoice (fun i : Fin 5 =>
    (zf_check_l M Z hb (args i)).imp fun _ h => h.1)
  refine ⟨τ,ck,forces_countable C O count cr_tree_total_m cr_tree_total_m_freeClosed τ
    (fun i => check_name_l M (check_range_l M Z) hb (ck i)) hb ?_⟩
  intro G g gb ξ val
  let ZE := preserves_zf_l O Z g
  obtain ⟨j,check,full,inj⟩ := check_map_l O Z g gb
  let e : FullMap M (extension_l M Z P U P G) := ⟨j,inj,full⟩
  have cg x := (gval_check_map_l O Z g gb j check x (j x)).mpr rfl
  have before := Cr_force_cover_d.truth_l C cov O g j cg
  have same n : ξ.bound n = j (args n) := qval_unique_l (val n) (check _ _ (ck n))
  have eq : ξ.bound = fun i => [j w,j B,j K,j V,j W].get i :=
    funext (Fin.cases (same 0) (Fin.cases (same 1) (Fin.cases (same 2)
      (Fin.cases (same 3) (Fin.cases (same 4) (fun n => n.elim0))))))
  apply (cr_tree_total_sat_l ZE ξ).mpr
  rw [eq]
  obtain ⟨p,n⟩ := lift ZE e
  exact fun x fx => (before x fx).elim (fun h => Or.inl (p x h)) (fun h => Or.inr (n x h))

attribute [local simp] cr_force_cover_fields_m_freeClosed in
set_predicate Issue30_local_covers_d / issue30_local_covers_m (a:8) bound in M
    using Z, Z.1, I satisfies issue30_local_covers_sat_l :=
  ⟪(∃ S, groundPair_sat_l(a[1] ,a[2] ,a[3] ,a[4] ,a[5] ,a[6] ,a[7] ,S)) ∧
    (∀ P U, Formula.satisfies_cardinalLess_iff(P,a[0]) → cond_order_sat_l(P,U,P) →
     ∃ T S, groundPair_sat_l(a[1] ,a[2] ,a[3] ,a[4] ,a[5] ,a[6] ,T,S) ∧
       cr_force_cover_sat_l(P,U,a[1] ,a[5] ,a[6] ,T,S))⟫

private theorem issue30_countable_sum
    (count : ∃ f : Nat → M.Domain, Function.Surjective f)
    (a : Fin 8 → M.Domain) (input : Issue30_local_covers_d C a) :
    Steel_uniform_pair_d C a := by
  obtain ⟨⟨S₀,ground⟩,loc⟩ := input
  let w := a 1
  let R := a 2
  let A := a 3
  let H := a 4
  let Y := a 5
  let F := a 6
  let T₀ := a 7
  change GroundPair Z w R A H Y F T₀ S₀ at ground
  have real := ground.1
  obtainₛ power, hp := ⟪𝒫(F)⟫
  obtainₛ L, lp := ⟪t ∈ power | GroundPair(w,R,A,H,Y,F,t,S₀)⟫ using I
  obtainₛ D, dp := ⟪s ∈ power | GroundPair(w,R,A,H,Y,F,T₀,s)⟫ using I
  have left t : M.mem t L ↔ GroundPair Z w R A H Y F t S₀ :=
    (lp t).trans ⟨And.right,fun h => ⟨(hp t).mpr h.2.2.2.1.1,h⟩⟩
  have right s : M.mem s D ↔ GroundPair Z w R A H Y F T₀ s :=
    (dp s).trans ⟨And.right,fun h => ⟨(hp s).mpr h.2.2.2.2.1.1,h⟩⟩
  have both {T S} (pair : GroundPair Z w R A H Y F T S) : M.mem T L ∧ M.mem S D := by
    obtain ⟨r,p,f,t,s,read⟩ := pair
    obtain ⟨_,_,_,t₀,s₀,old⟩ := ground
    exact ⟨(left T).mpr ⟨r,p,f,t,s₀,fun x fx => ⟨(read x fx).1,(old x fx).2⟩⟩,
      (right S).mpr ⟨r,p,f,t₀,s,fun x fx => ⟨(old x fx).1,(read x fx).2⟩⟩⟩
  obtain ⟨H',B,K,V,W,ord,letters,words,tV,tW,sums⟩ :=
    issue30_twin_sum.{u,u} C real.1 ground.2.1 ground.2.1 ground.2.2.1 ground.2.2.1
      (fun t ht => ((left t).mp ht).2.2.2.1) (fun s hs => ((right s).mp hs).2.2.2.2.1)
  let self : FullMap M M := ⟨id,fun _ _ h => h,fun X y =>
    ⟨fun h => ⟨y,h,rfl⟩,fun ⟨z,h,eq⟩ => eq ▸ h⟩⟩
  obtain ⟨pos,neg⟩ := sums Z self
  have pair : GroundPair Z w R A H' B K V W := by
    refine ⟨real,letters,words,tV,tW,?_⟩
    intro x fx
    have g := ground.2.2.2.2.2 x fx
    refine ⟨(pos x).trans ⟨?_,?_⟩,(neg x).trans ⟨?_,?_⟩⟩
    · rintro ⟨T,hT,q⟩
      exact (((left T).mp hT).2.2.2.2.2 x fx).1.mp q
    · exact fun ax => ⟨T₀,(both ground).1,g.1.mpr ax⟩
    · rintro ⟨S,hS,q⟩
      exact (((right S).mp hS).2.2.2.2.2 x fx).2.mp q
    · exact fun ax => ⟨S₀,(both ground).2,g.2.mpr ax⟩
  refine ⟨H',B,K,V,W,ord,pair,?_⟩
  intro P U less O
  obtain ⟨T,S,old,cov⟩ := loc P U less O
  obtain ⟨tl,sd⟩ := both old
  refine (qComplements_iff P U w B K V W).mpr (force_complement C O pair
    (issue30_force_cover_mono_countable C count O cov ?_))
  intro N ZN e J
  obtain ⟨ps,ns⟩ := sums ZN e
  exact ⟨fun x h => (ps x).mpr ⟨T,tl,h⟩,fun x h => (ns x).mpr ⟨S,sd,h⟩⟩

/-- Both trees, not just the negative one, can depend on the poset.
The only common support asked for here is a word space; it need not
even come from an ordinal. A seed pair avoids a vacuous small-poset
test and supplies no generic coverage. -/
theorem issue30_small_complement {δ w R A H Y F T₀ S₀ : M.Domain}
    (seed : GroundPair Z w R A H Y F T₀ S₀)
    (loc : ∀ P U, M.CardinalLess I P δ → Cond_order_d M P U P →
      ∃ T S, GroundPair Z w R A H Y F T S ∧ Cr_force_cover_d (M:=M) P U w Y F T S) :
    ∃ Ω Q K V W, M.IsOrdinal Ω ∧ GroundPair Z w R A Ω Q K V W ∧
      ∀ P U, M.CardinalLess I P δ → Cond_order_d M P U P →
        QComplements (M:=M) P U w Q K V W := by
  let ρ : Env M 8 := ⟨fun i => [δ,w,R,A,H,Y,F,T₀].get i,fun _ => w⟩
  obtain ⟨N,_,th,η,transfer,f,onto⟩ := FirstOrderSemantics.countable_env_l M Z.1 ρ
  let CN := (th ZFC).mpr C
  have prem := (issue30_local_covers_sat_l C ρ).mpr ⟨⟨S₀,seed⟩,loc⟩
  have np := (issue30_local_covers_sat_l CN η).mp
    ((transfer _ issue30_local_covers_m_freeClosed).mp prem)
  have out := issue30_countable_sum CN ⟨f,onto⟩ η.bound np
  exact (steel_uniform_pair_sat_l C (ZF.modelsKP Z) ρ).mp ((transfer _ steel_uniform_pair_m_freeClosed).mpr
    ((steel_uniform_pair_sat_l CN (ZF.modelsKP (ZFC.models_zf_l CN)) η).mpr out))

#print axioms issue30_small_complement
#print axioms issue30_twin_sum
#print axioms issue30_force_cover_mono_countable
end UltimateL.Intro.WeakCollapse

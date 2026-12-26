import UltimateL_TdHitMeasure

/-!
# Base hits at every internal length

The inductive invariant is a large set of successful inputs. The successor
case intersects the preimage of the old large set under the Steel map with
the simultaneous comparison set. Upward closure then gives membership of
the exact set produced by separation in `base_tag_preimage_exists`.
-/

namespace UltimateL.Sealing.Measure.BaseHit

open YesMetaZFC.SetTheory
open Definitional.Project InnerModel Internal Descriptive LargeCardinal Stationary
open YesMetaZFC.Model.Forcing.Internal

universe u
variable {M : Structure.{u}}

/-- The induction predicate refers only to internal graphs. -/
set_predicate Level / level_m (Q D P W T n) in M :=
  ⟪∀ s g μ, rd_entry0_sat_l(n,s,P) → rd_entry0_sat_l(n,g,W) →
    rd_entry0_sat_l(n,μ,T) → ∃ E ∈ μ, ∀ a ∈ E, ∀ v, rd_entry0_sat_l(a,v,g) →
      ∃ q ∈ D, fn0_sat_l(n,Q,q) ∧ Td_zip_d(s,v,q)⟫

/-- The last equation of `internal_orbit_family_exists`. -/
def Recurs (Z : M.Models ZF) (w X p W : M.Domain) : Prop :=
  ∀ k n g h, M.mem k w → M.mem n w → M.SuccessorOf n k →
    Rd_entry_d (M := M) k g W → Rd_entry_d (M := M) n h W →
    ∀ a v, Rd_entry_d (M := M) a v h ↔ M.mem a X ∧ ∃ b u,
      Rd_entry_d (M := M) a b p ∧ Rd_entry_d (M := M) b u g ∧
        OrbitSnoc_d (ZF.modelsKP Z) k u a v

variable {w R A κ x W Q S D J B Y : M.Domain}
  {d : RQNodeData (M := M) w R A κ} {m : InternalLabelMaps (M := M) d}

theorem tower_row {k s μ : M.Domain} (tw : InternalRealTower (M := M) d m x)
    (ks : Rd_entry_d (M := M) k s tw.prefixGraph)
    (km : Rd_entry_d (M := M) k μ tw.towerGraph) :
    ∃ l, Rd_entry_d (M := M) s l m.L ∧ Rd_entry_d (M := M) l μ d.G ∧
      FilterZF.Maximal_d (ℳ := M) d.X μ := by
  obtain ⟨s',ks',sm⟩ := (tw.tower_spec k μ).mp km
  have eq := unique_edge tw.prefixFn ks' ks
  subst s'
  obtain ⟨l,sl,lm⟩ := (m.measureMap_spec s μ).mp sm
  let idx : NodeIndex (M := M) w := ⟨l,(m.labelFn.bound_l sl).2⟩
  exact ⟨l,sl,lm,(m.measure_eq_chosen idx sl sm).symm ▸ (d.good idx).1⟩

/-- The new pair of labels gives the same step for every extension of `t`. -/
theorem extend_step {l r t y : M.Domain}
    (tr : Rd_entry_d (M := M) t r m.L) (st : Step (M := M) d.Q x l r)
    (ty : M.MemberSubset t y) : Step (M := M) d.Q y l r := by
  obtain ⟨s,t',ls,rt',sub,_,h⟩ := st
  obtain ⟨_,fq⟩ := d.labels.1
  have eq := unique_edge fq rt' ((m.label_spec _ _).mp tr).2
  subst t'
  exact ⟨s,t,ls,((m.label_spec _ _).mp tr).2,sub,ty,h⟩

section
variable (Z : M.Models ZF)
local_alias "I" => kp_pair_l (ZF.modelsKP Z)

theorem slice_word {X n g a v : M.Domain}
    (seq : M.IsSequenceOfLength I W w)
    (slices : ∀ k, M.mem k w → ∃ g, IsOrbitSlice_d X W k g)
    (hn : M.mem n w) (ng : Rd_entry_d (M := M) n g W)
    (av : Rd_entry_d (M := M) a v g) : Fn0_d (M := M) n X v := by
  obtain ⟨g',ng',V,words,fg⟩ := slices n hn
  have eq := seq.2.1.2 n g' g ng' ng
  subst g'
  exact (words v).mp (fg.bound_l av).2

theorem snoc_sub {k X u a v : M.Domain}
    (fu : Fn0_d (M := M) k X u) (snoc : OrbitSnoc_d (ZF.modelsKP Z) k u a v) :
    M.MemberSubset u v := by
  intro z hz
  obtain ⟨i,b,ib⟩ := (fn0_function_l (ZF.modelsKP Z) fu).1.1 z hz
  obtain ⟨z',ib',hz'⟩ := (snoc.1 i b).mpr (.inl ⟨z,ib,hz⟩)
  exact (I.unique ib' ib) ▸ hz'

/-- Read the last two orbit entries. The older one is `p(a)`, so the
simultaneous Steel drop is exactly the rank comparison of this word. -/
theorem last_comparison {k n s t l r g a b u v : M.Domain}
    (hw : M.IsOmega w)
    (slices : ∀ j, M.mem j w → ∃ g, IsOrbitSlice_d d.X W j g)
    (recurs : Recurs Z w d.X d.p W)
    (bad : ∀ y, M.mem y B ↔ M.mem y R ∧ ¬ M.mem y A)
    (fj : Fn0_d (M := M) B Y J)
    (law : ∀ y F, Rd_entry_d (M := M) y F J → Witness (M := M) w d.X d.Q d.p d.G y F)
    (hk : M.mem k w) (sn : M.SuccessorOf n k)
    (fs : Fn0_d (M := M) k w s) (ft : Fn0_d (M := M) n w t)
    (st : M.MemberSubset s t)
    (sl : Rd_entry_d (M := M) s l m.L) (tr : Rd_entry_d (M := M) t r m.L)
    (kg : Rd_entry_d (M := M) k g W) (ab : Rd_entry_d (M := M) a b d.p)
    (bu : Rd_entry_d (M := M) b u g) (snoc : OrbitSnoc_d (ZF.modelsKP Z) k u a v)
    (fv : Fn0_d (M := M) n d.X v)
    (test : ∀ y, M.mem y R → Test (M := M) J t d.p l r y a) :
    Top (M := M) w m.L J n t v := by
  intro y F yF ty i hi k' _ sk' sn' s' fs' st' α β old new
  have eq := pred_unique Z (hw.members_areOrdinals (ZF.modelsKP Z) k hk) sn' sn
  subst k'
  have es := same_length Z fs' fs (prefix_mono Z fs' fs ft st' st (fun _ h => h))
  subst s'
  obtain ⟨g₀,ig₀,_⟩ := slices i hi
  obtain ⟨_,_,_,_,_,prev⟩ := (recurs i k g₀ g hi hk sk' ig₀ kg b u).mp bu
  have ib : Rd_entry_d (M := M) i b v :=
    (snoc.1 i b).mpr (.inl ((prev.1 i b).mpr (.inr ⟨rfl,rfl⟩)))
  have ka : Rd_entry_d (M := M) k a v := (snoc.1 k a).mpr (.inr ⟨rfl,rfl⟩)
  obtain ⟨l',f,b',sl',lf,ib',bf⟩ := old
  obtain ⟨r',h,a',tr',rh,ka',ah⟩ := new
  have el := unique_edge m.labelFn sl' sl
  have er := unique_edge m.labelFn tr' tr
  have eb := unique_edge fv ib' ib
  have ea := unique_edge fv ka' ka
  subst l' r' b' a'
  have hy := ((bad y).mp (fj.bound_l yF).1).1
  obtain ⟨b₀,α₀,β₀,ab₀,bf₀,ah₀,lt⟩ := test y hy F yF ty f h lf rh
  have eb₀ := unique_edge d.projection ab₀ ab
  subst b₀
  obtain ⟨_,_,_,_,good,_⟩ := law y F yF
  have eα := unique_edge (good l (m.labelFn.bound_l sl).2 f lf) bf₀ bf
  have eβ := unique_edge (good r (m.labelFn.bound_l tr).2 h rh) ah₀ ah
  subst α₀ β₀
  exact lt
end

section
variable (C : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l C
local_alias "I" => kp_pair_l (ZF.modelsKP Z)

/-- All levels, including nonstandard lengths, are obtained by a single
induction with a separated predicate over the internal natural numbers. -/
theorem large_levels (hw : M.IsOmega w) (real : Baire_d I w R)
    (ok : M.IsOrdinal κ) (wk : M.mem w κ)
    (tw : InternalRealTower (M := M) d m x) (hx : M.mem x R)
    (pair : M.IsCartesianProduct I Q w d.X) (words : Fseq_space_d I w Q S)
    (fj : Fn0_d (M := M) B Y J)
    (bad : ∀ y, M.mem y B ↔ M.mem y R ∧ ¬ M.mem y A)
    (law : ∀ y F, Rd_entry_d (M := M) y F J → Witness (M := M) w d.X d.Q d.p d.G y F)
    (tree : ∀ q, M.mem q D ↔ M.mem q S ∧ Allowed (M := M) w d.X Q m.L J q)
    (seq : M.IsSequenceOfLength I W w)
    (slices : ∀ k, M.mem k w → ∃ g, IsOrbitSlice_d d.X W k g)
    (recurs : Recurs Z w d.X d.p W) :
    ∀ n, M.mem n w → Level (M := M) Q D tw.prefixGraph W tw.towerGraph n := by
  let kp := ZF.modelsKP Z
  intro n hn
  apply hw.induction (fun j => Level (M := M) Q D tw.prefixGraph W tw.towerGraph j) _ _ _ n hn
  · obtainₛ K, hK := ⟪j ∈ w | Level(Q,D,tw.prefixGraph,W,tw.towerGraph,j)⟫
    exact ⟨K,hK⟩
  · intro o ho s g μ os og om
    obtain ⟨ho',fs,_⟩ := (tw.prefix_spec o s).mp os
    obtain ⟨_,_,_,u⟩ := tower_row tw os om
    refine ⟨d.X,u.1.2.1,?_⟩
    intro a _ v av
    have fv := slice_word Z seq slices ho' og av
    obtain ⟨q,fq,zip⟩ := td_zip_exists_l Z pair fs fv
    refine ⟨q,(tree q).mpr ⟨(words q).mpr ⟨o,ho',fn0_function_l kp fq⟩,?_⟩,fq,zip⟩
    intro j _ _ _ r _ _ fr _ rq _ _ _ _ _ _ k _ _ sj
    exact (ho k (dom_sub fr fq rq k sj.predecessor_mem)).elim
  · intro k hk ih n' sn t h ν nt nh nm
    obtain ⟨hn',ft,tx⟩ := (tw.prefix_spec n' t).mp nt
    obtain ⟨s,_,ks⟩ := tw.prefixFn.2.1 k hk
    obtain ⟨μ,_,km⟩ := tw.towerFn.2.1 k hk
    obtain ⟨g,kg,_⟩ := slices k hk
    obtain ⟨E,hE,hit⟩ := ih s g μ ks kg km
    obtain ⟨_,fs,sx⟩ := (tw.prefix_spec k s).mp ks
    obtain ⟨l,sl,_,_⟩ := tower_row tw ks km
    obtain ⟨r,tr,rm,u⟩ := tower_row tw nt nm
    have succ : ∀ z, M.mem z n' ↔ M.mem z k ∨ z = k := fun z =>
      (sn z).trans (or_congr_right ⟨Z.1.eq_of_same_members z k,fun e => e ▸ fun _ => Iff.rfl⟩)
    have st := prefix_mono Z fs ft (fn0_of_function_l kp ((real.2 x).mp hx)) sx tx
      (fun z hz => (sn z).mpr (.inl hz))
    have step := tw.step_succ Z real hx hn' succ ks nt sl tr
    obtain ⟨H,hH,all⟩ := simultaneous C real ok wk (d := d) fj law
      (m.labelFn.bound_l sl).2 (m.labelFn.bound_l tr).2 rm
      (fun _ ty => extend_step (m := m) tr step ty)
    obtain ⟨L,hL,proj⟩ := tw.tower_projects Z real hx hn' succ km nm E hE
    obtain ⟨U,hU,ul,uh⟩ := u.1.2.2.2 L H hL hH
    refine ⟨U,hU,?_⟩
    intro a ha v av
    obtain ⟨b,hb,ab⟩ := proj a (ul a ha)
    obtain ⟨_,b',v₀,ab',bv₀,snoc⟩ := (recurs k n' g h hk hn' sn kg nh a v).mp av
    have eb := unique_edge d.projection ab' ab
    subst b'
    obtain ⟨q₀,hq₀,fq₀,zip₀⟩ := hit b hb v₀ bv₀
    have fv₀ := slice_word Z seq slices hk kg bv₀
    have fv := slice_word Z seq slices hn' nh av
    obtain ⟨q,fq,zip⟩ := td_zip_exists_l Z pair ft fv
    have sub := (zip₀.subset_l Z fs fv₀ fq₀ zip).mpr ⟨st,snoc_sub Z fv₀ snoc⟩
    have now := last_comparison Z (m := m) hw slices recurs bad fj law hk sn
      fs ft st sl tr kg ab bv₀ snoc fv (all a (uh a ha))
    have adm := allowed_snoc Z hw sn fq₀ ft fv fq zip sub ((tree q₀).mp hq₀).2 now
    exact ⟨q,(tree q).mpr ⟨(words q).mpr ⟨n',hn',fn0_function_l kp fq⟩,adm⟩,fq,zip⟩

/-- The exact base preimage has measure one, before pushing forward to words. -/
theorem base_preimage (hw : M.IsOmega w) (real : Baire_d I w R)
    (ok : M.IsOrdinal κ) (wk : M.mem w κ)
    (tw : InternalRealTower (M := M) d m x) (hx : M.mem x R)
    (pair : M.IsCartesianProduct I Q w d.X) (words : Fseq_space_d I w Q S)
    (fj : Fn0_d (M := M) B Y J)
    (bad : ∀ y, M.mem y B ↔ M.mem y R ∧ ¬ M.mem y A)
    (law : ∀ y F, Rd_entry_d (M := M) y F J → Witness (M := M) w d.X d.Q d.p d.G y F)
    (tree : ∀ q, M.mem q D ↔ M.mem q S ∧ Allowed (M := M) w d.X Q m.L J q)
    (seq : M.IsSequenceOfLength I W w)
    (slices : ∀ k, M.mem k w → ∃ g, IsOrbitSlice_d d.X W k g)
    (recurs : Recurs Z w d.X d.p W) :
    ∀ n s g Xn μ, M.mem n w → Rd_entry_d n s tw.prefixGraph →
      IsOrbitSlice_d d.X W n g → Rq_words_d n d.X Xn → Rd_entry_d n μ tw.towerGraph →
      ∃ R_hit, (∀ a, M.mem a R_hit ↔ M.mem a d.X ∧ ∀ v, Rd_entry_d a v g →
        ∃ q, M.mem q D ∧ Fn0_d n Q q ∧ Td_zip_d s v q) ∧ M.mem R_hit μ := by
  intro n s g _ μ hn ns slice _ nm
  obtain ⟨_,_,_,u⟩ := tower_row tw ns nm
  obtain ⟨E,hE,hit⟩ := large_levels C hw real ok wk tw hx pair words fj bad law tree
    seq slices recurs n hn s g μ ns slice.1 nm
  obtain ⟨H,hH⟩ := base_tag_preimage_exists Z (n := n) (Q := Q) (Y := d.X)
    (D := D) (s := s) (g := g)
  exact ⟨H,hH,u.1.2.2.1 E H hE
    (fun a ha => (hH a).mpr ⟨u.1.1 E hE a ha,hit a ha⟩)
    (fun a ha => ((hH a).mp ha).1)⟩

end

end UltimateL.Sealing.Measure.BaseHit

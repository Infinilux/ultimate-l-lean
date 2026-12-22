import UltimateL_TdHitInduction
import YesMetaZFC.SetTheory.LargeCardinal.Demand.PrefixPullbackProjection

/-!
# Soundness of the simultaneous tree and unconditional base hits

The same `D` is used at every real. A branch over a bad real supplies
a smaller member below every element of a nonempty internal set of ranks.
Foundation inside the model precludes this even when `ω` is nonstandard.
-/

namespace UltimateL.Sealing.Measure.BaseHit

open YesMetaZFC.SetTheory
open Definitional.Project InnerModel Internal Descriptive LargeCardinal Stationary
open YesMetaZFC.Model.Forcing.Internal

universe u
variable {M : Structure.{u}}

variable {w R A κ Q S D J B Y x : M.Domain}
  {d : RQNodeData (M := M) w R A κ} {m : InternalLabelMaps (M := M) d}

section
variable (Z : M.Models ZF)
local_alias "I" => kp_pair_l (ZF.modelsKP Z)

theorem restrict_height {L F s v v' i k α : M.Domain}
    (res : M.IsRestrictionOf I v' v k) (ik : M.mem i k)
    (h : Height (M := M) L F s v i α) : Height (M := M) L F s v' i α := by
  obtain ⟨l,f,a,sl,lf,ia,af⟩ := h
  exact ⟨l,f,a,sl,lf,(res.2 i a).mpr ⟨ik,ia⟩,af⟩

/-- No branch of the constructed tree lies above a real in the domain
of the selected bad-branch graph. -/
theorem projection_sound (hw : M.IsOmega w) (real : Baire_d I w R)
    (pair : M.IsCartesianProduct I Q w d.X) (words : Fseq_space_d I w Q S)
    (fj : Fn0_d (M := M) B Y J)
    (bad : ∀ y, M.mem y B ↔ M.mem y R ∧ ¬ M.mem y A)
    (law : ∀ y F, Rd_entry_d (M := M) y F J → Witness (M := M) w d.X d.Q d.p d.G y F)
    (tree : ∀ q, M.mem q D ↔ M.mem q S ∧ Allowed (M := M) w d.X Q m.L J q)
    (hx : M.mem x R) (proj : Tp_projection_d I w w Q S D x) : M.mem x A := by
  let kp := ZF.modelsKP Z
  have fx := (real.2 x).mp hx
  obtain ⟨v,b,fv,fb,zip,branch⟩ :=
    (tp_zip_branch_l Z pair (fn0_of_function_l kp fx)).mp proj
  apply Classical.byContradiction
  intro xa
  obtain ⟨F,_,xF⟩ := fj.2.1 x ((bad x).mpr ⟨hx,xa⟩)
  obtain ⟨U,_,_,ff,good,_⟩ := law x F xF
  have total (i j : M.Domain) (hi : M.mem i w) (hj : M.mem j w) :
      ∃ s α, Fn0_d (M := M) j w s ∧ M.MemberSubset s x ∧ M.mem α U ∧
        Height (M := M) m.L F s v i α := by
    obtain ⟨s,fs,rs,_⟩ := ds_prefix_l I Z hw fx hj
    have fs' := fn0_of_function_l kp fs
    obtain ⟨l,hl,sl⟩ := m.labelFn.2.1 s ((m.mem_Pref s).mpr ⟨j,hj,fs'⟩)
    obtain ⟨f,_,lf⟩ := ff.2.1 l hl
    obtain ⟨a,ha,ia⟩ := fv.2.1 i hi
    obtain ⟨α,hα,af⟩ := (good l hl f lf).2.1 a ha
    exact ⟨s,α,fs',(ds_restrict_iff_l I fs fx.1).mp rs,hα,l,f,a,sl,lf,ia,af⟩
  obtainₛ H, hH := ⟪α ∈ U | ∃ i ∈ w, ∃ j ∈ w, Formula.satisfies_isSuccessor_iff(j,i) ∧
    ∃ s, fn0_sat_l(j,w,s) ∧ s ⊆ x ∧ Height(m.L,F,s,v,i,α)⟫
  have nonempty : ∃ α, M.mem α H := by
    obtain ⟨o,_,ho⟩ := hw.1.1
    obtain ⟨j,sj,hj⟩ := hw.1.2 o ho
    obtain ⟨s,α,fs,sx,hα,height⟩ := total o j ho hj
    exact ⟨α,(hH α).mpr ⟨hα,o,ho,j,hj,sj,s,fs,sx,height⟩⟩
  obtain ⟨α,hα,least⟩ := KP.mem_minimal_exists_d kp nonempty
  obtain ⟨_,i,hi,j,hj,sj,s,fs,sx,old⟩ := (hH α).mp hα
  obtain ⟨k,sk,hk⟩ := hw.1.2 j hj
  obtain ⟨t,β,ft,tx,hβ,new⟩ := total j k hj hk
  apply least β ((hH β).mpr ⟨hβ,j,hj,k,hk,sk,t,ft,tx,new⟩)
  have jk : M.MemberSubset j k := fun z hz => (sk z).mpr (.inl hz)
  have st := prefix_mono Z fs ft (fn0_of_function_l kp fx) sx tx jk
  have fbf := fn0_function_l kp fb
  obtain ⟨q,hq,rq⟩ := (tree_branch_l I Z hw words fbf).mp branch k hk
  have fq := fn0_of_function_l kp (rq.isSetFunctionFromTo fbf (hw.transitive kp k hk))
  obtain ⟨u,fu,ru,_⟩ := ds_prefix_l I Z hw (fn0_function_l kp fv) hk
  have rt := (ds_restrict_iff_l I (fn0_function_l kp ft) fx.1).mpr tx
  have z := zip.restrict_l Z rt ru rq
  have top := ((tree q).mp hq).2 k hk t u q ft (fn0_of_function_l kp fu) fq z (fun _ h => h)
  exact top x F xF tx i hi j hj sj sk s fs st α β
    (restrict_height Z ru (jk i sj.predecessor_mem) old)
    (restrict_height Z ru sk.predecessor_mem new)

end

end UltimateL.Sealing.Measure.BaseHit

namespace UltimateL.Sealing.Measure

open YesMetaZFC.SetTheory
open Definitional.Project InnerModel Internal Descriptive LargeCardinal Stationary
open YesMetaZFC.Model.Forcing.Internal

universe u
variable {M : Structure.{u}} (C : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l C
local_alias "I" => kp_pair_l (ZF.modelsKP Z)

/-- BaseHit, with the tree constructed **before** quantification over reals,
towers and orbit lengths. The only orbit premises are conclusions of
`internal_orbit_family_exists`. Soundness rules out the full-tree shortcut. -/
theorem RQNodeData.exists_base_hit {w R A κ : M.Domain}
    (hw : M.IsOmega w) (real : Baire_d I w R)
    (ok : M.IsOrdinal κ) (wk : M.mem w κ)
    (d : RQNodeData (M := M) w R A κ) (m : InternalLabelMaps (M := M) d) :
    ∃ Q S D, M.IsCartesianProduct I Q w d.X ∧ Fseq_space_d I w Q S ∧ Tree_d S D ∧
      (∀ x, M.mem x R → Tp_projection_d I w w Q S D x → M.mem x A) ∧
      ∀ x, M.mem x R → ∀ (tw : InternalRealTower (M := M) d m x) W,
        M.IsSequenceOfLength I W w →
        (∀ k, M.mem k w → ∃ g, IsOrbitSlice_d d.X W k g) →
        BaseHit.Recurs Z w d.X d.p W →
        ∀ n s g Xn μ, M.mem n w → Rd_entry_d n s tw.prefixGraph →
          IsOrbitSlice_d d.X W n g → Rq_words_d n d.X Xn → Rd_entry_d n μ tw.towerGraph →
          ∃ R_hit, (∀ a, M.mem a R_hit ↔ M.mem a d.X ∧ ∀ v, Rd_entry_d a v g →
            ∃ q, M.mem q D ∧ Fn0_d n Q q ∧ Td_zip_d s v q) ∧ M.mem R_hit μ := by
  obtain ⟨B,Y,J,fj,bad,law⟩ := BaseHit.choose_witnesses C d
  obtain ⟨Q,pair⟩ := ZF.exists_cartesianProduct Z I w d.X
  obtain ⟨S,words⟩ := ZF.fseq_space_exists_l I Z hw Q
  obtain ⟨D,tree,criterion⟩ := BaseHit.tree_exists Z w d.X Q m.L J S
  refine ⟨Q,S,D,pair,words,tree,?_,?_⟩
  · intro x hx proj
    exact BaseHit.projection_sound Z (d := d) (m := m) hw real pair words fj bad law
      criterion hx proj
  · intro x hx tw W seq slices recurs
    exact BaseHit.base_preimage C hw real ok wk tw hx pair words fj bad law criterion
      seq slices recurs

end UltimateL.Sealing.Measure

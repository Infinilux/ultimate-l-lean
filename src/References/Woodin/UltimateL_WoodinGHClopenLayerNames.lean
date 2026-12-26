import UltimateL_WoodinGHVoteLowRetract
import UltimateL_WoodinGHRealCollection
namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel Internal Descriptive LargeCardinal FilterZF Ideal
open UltimateL.Sealing UltimateL.Sealing.Measure
open UltimateL.Sealing.Reduction UltimateL.Intro.Wadge UltimateL.Intro.WeakCollapse
open UltimateL.Intro.Remark44.Bounded
open Pmax InnerModel.Relative
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "J" => kp_pair_l (ZF.modelsKP Z)

include Z

/-- A single true coordinate distinguishes the two inverse-index reals. -/
theorem gh_index_separating_digit {w f g : M.Domain}
    (hw : M.IsOmega w) (idx : Kc_index_d J w f g) :
    ∃ i d e, M.mem i w ∧ Rd_entry_d i d f ∧ Rd_entry_d i e g ∧ d ≠ e := by
  apply Classical.byContradiction
  intro no
  apply gh_index_distinct Z hw idx
  apply idx.fst.ext_l Z.1 idx.snd
  intro i iw
  obtain ⟨d,_,id'⟩ := idx.fst.2.1 i iw
  obtain ⟨e,_,ie⟩ := idx.snd.2.1 i iw
  have eq : d = e := Classical.byContradiction fun neq => no ⟨i,d,e,iw,id',ie,neq⟩
  exact ⟨d,id',eq.symm ▸ ie⟩

/-- A second real tag in f's colour, but unequal to f, is obtained by
changing the immediately following digit. This does not use choice of
a second tag from an externally chosen family of reals. -/
theorem gh_auxiliary_low_tag {w f i d : M.Domain}
    (hw : M.IsOmega w) (ff : Fn0_d w w f) (iw : M.mem i w) (id' : Rd_entry_d i d f) :
    ∃ t, Fn0_d w w t ∧ Rd_entry_d i d t ∧ t ≠ f := by
  let K := ZF.modelsKP Z
  obtain ⟨j,ij,jw⟩ := hw.1.2 i iw
  obtain ⟨a,aw,ja⟩ := ff.2.1 j jw
  obtain ⟨b,ab,bw⟩ := hw.1.2 a aw
  have ne : i ≠ j := fun h => KP.mem_irrefl_d K j (h ▸ ij.predecessor_mem)
  have nb : b ≠ a := fun h => KP.mem_irrefl_d K a (h ▸ ab.predecessor_mem)
  obtainₛ (point) t,tf,read := ⟪x ∈ w ↦ y ∈ w |
    (x = j ∧ y = b) ∨ (x ≠ j ∧ rd_entry0_sat_l(x,y,f))⟫ using J
  case value =>
    intro x xw
    by_cases eq : x = j
    · exact ⟨b,bw,.inl ⟨eq,rfl⟩,
        fun _ law => law.elim (fun l => l.2.symm) (fun r => (r.1 eq).elim)⟩
    · obtain ⟨y,yw,xy⟩ := ff.2.1 x xw
      exact ⟨y,yw,.inr ⟨eq,xy⟩,fun z law =>
        law.elim (fun l => (eq l.1).elim) (fun r => (fn0_function_l K ff).1.2 x y z xy r.2)⟩
  refine ⟨t,fn0_of_function_l K tf,(read i d).mpr ⟨iw,.inr ⟨ne,id'⟩⟩,?_⟩
  intro eq
  have jb := (read j b).mpr ⟨jw,.inl ⟨rfl,rfl⟩⟩
  exact nb ((fn0_function_l K ff).1.2 j b a (eq ▸ jb) ja)

set_predicate GhTagLayerDispatch / ghTagLayerDispatch_m (w R f g i d T F B e c z) in M :=
  ⟪∃ a ∈ R, ∃ b ∈ R, GhCodePair(w,f,g,a,b,c) ∧
    ((GhEqual(b,f) ∧ GhEqual(z,a)) ∨ (¬ GhEqual(b,f) ∧
      ((rd_entry0_sat_l(i,d,b) ∧ rd_entry0_sat_l(a,z,B)) ∨
       (¬ rd_entry0_sat_l(i,d,b) ∧
        ((z ∉ T ∧ rd_entry0_sat_l(a,z,F)) ∨
         (GhEqual(z,e) ∧ ∃ x ∈ T, rd_entry0_sat_l(a,x,F)))))))⟫

set_predicate GhLowTagColour / ghLowTagColour_m (w R f g i d c) in M :=
  ⟪∃ a ∈ R, ∃ b ∈ R, GhCodePair(w,f,g,a,b,c) ∧ rd_entry0_sat_l(i,d,b)⟫

/-- Membership in the lower name block is decided by one digit of the
right coordinate, not equality of that coordinate with the marker f. -/
theorem gh_low_tag_colour_clopen {w R f g i d C : M.Domain}
    (real : Baire_d J w R) (idx : Kc_index_d J w f g)
    (iw : M.mem i w) (law : ∀ x, M.mem x C ↔ M.mem x R ∧ GhLowTagColour (M := M) w R f g i d x) :
    ∀ x, M.mem x R → ∃ n, M.mem n w ∧
      ∀ y, M.mem y R → Initial (M := M) n x y → (M.mem x C ↔ M.mem y C) := by
  let K := ZF.modelsKP Z
  have fr a (af : Fn0_d w w a) := (real.2 a).mpr (fn0_function_l K af)
  have rf a (ar : M.mem a R) := fn0_of_function_l K ((real.2 a).mp ar)
  intro x xr
  obtain ⟨n,suc,nw⟩ := real.1.1.2 i iw
  have small := (real.1.isOrdinal K).transitive.memberSubset nw
  refine ⟨n,nw,?_⟩
  intro y yr near
  obtain ⟨a,b,af,bf,p⟩ := gh_unpair_real Z idx (rf x xr)
  obtain ⟨a',b',af',bf',p'⟩ := gh_unpair_real Z idx (rf y yr)
  have point x a b (xr : M.mem x R) (af : Fn0_d w w a) (bf : Fn0_d w w b)
      (pair : GhCodePair w f g a b x) : M.mem x C ↔ Rd_entry_d i d b := by
    constructor
    · intro xc
      obtain ⟨_,u,ur,v,vr,px,iv⟩ := (law x).mp xc
      exact (gh_codePair_inj Z idx (rf u ur) (rf v vr) af bf px pair).2 ▸ iv
    · exact fun ib => (law x).mpr ⟨xr,a,fr a af,b,fr b bf,pair,ib⟩
  have right := (gh_pair_prefix_components Z idx af bf af' bf' small p p' near).2
  have dig : Rd_entry_d i d b ↔ Rd_entry_d i d b' := by
    constructor
    · exact right i suc.predecessor_mem d
    · intro ib'
      obtain ⟨e,_,ie⟩ := bf.2.1 i iw
      exact ( (fn0_function_l K bf').1.2 i e d (right i suc.predecessor_mem e ie) ib') ▸ ie
  exact (point x a b xr af bf p).trans (dig.trans (point y a' b' yr af' bf' p').symm)

/-- Name data for one specified lower transitive carrier. The field
"colour" is a genuine local continuity property on the model's Baire space. -/
structure GhClopenLayerNames (w R f g T V G C : M.Domain) : Prop where
  function : M.IsSetFunctionFromTo J G R V
  onto : M.IsSetSurjectiveOnto J G R V
  names : M.MemberSubset C R
  inhabited : ∃ c, M.mem c C
  colour : ∀ x, M.mem x R → ∃ n, M.mem n w ∧
    ∀ y, M.mem y R → Initial (M := M) n x y → (M.mem x C ↔ M.mem y C)
  preimage : ∀ a x, Rd_entry_d a x G → (M.mem a C ↔ M.mem x T)
  literal : GhLiteralAnchors (M := M) w R f g G

set_option maxHeartbeats 2500000 in
/-- Construct the clopen block and its internal name surjection together.
Canonical (x,f) always denotes x, the auxiliary low tag supplies every
other lower name, and the opposite-colour g tag supplies the upper
complement. This proves clopenness without restricting the original
surjections to be continuous. -/
theorem gh_construct_clopen_layer_names {w R f g T V F B : M.Domain}
    (real : Baire_d J w R) (idx : Kc_index_d J w f g)
    (rt : M.MemberSubset R T) (tv : M.MemberSubset T V)
    (outside : ∃ e, M.mem e V ∧ ¬ M.mem e T)
    (vf : M.IsSetFunctionFromTo J F R V) (vo : M.IsSetSurjectiveOnto J F R V)
    (tf : M.IsSetFunctionFromTo J B R T) (to : M.IsSetSurjectiveOnto J B R T) :
    ∃ G C, GhClopenLayerNames Z w R f g T V G C := by
  let K := ZF.modelsKP Z
  obtain ⟨e,ev,et⟩ := outside
  obtain ⟨i,d,k,iw,id',ik,dk⟩ := gh_index_separating_digit Z real.1 idx
  obtain ⟨t,tf',it,tne⟩ := gh_auxiliary_low_tag Z real.1 idx.fst iw id'
  have gnot : ¬ Rd_entry_d i d g := fun idg => dk ((fn0_function_l K idx.snd).1.2 i d k idg ik)
  have gne : g ≠ f := fun eq => gnot (eq.symm ▸ id')
  have rf a (ar : M.mem a R) := fn0_of_function_l K ((real.2 a).mp ar)
  have fr a (af : Fn0_d w w a) := (real.2 a).mpr (fn0_function_l K af)
  have inject c y z (h : GhTagLayerDispatch (M := M) w R f g i d T F B e c y)
      (hh : GhTagLayerDispatch (M := M) w R f g i d T F B e c z) : y = z := by
    obtain ⟨u,ur,v,vr,p,hy⟩ := h
    obtain ⟨u',ur',v',vr',p',hz⟩ := hh
    obtain ⟨rfl,rfl⟩ := gh_codePair_inj Z idx (rf u ur) (rf v vr) (rf u' ur') (rf v' vr') p p'
    by_cases eq : v = f
    · have yx := (hy.resolve_right (fun r => r.1 eq)).2
      have zx := (hz.resolve_right (fun r => r.1 eq)).2
      exact yx.trans zx.symm
    obtain ⟨_,hy⟩ := hy.resolve_left (fun l => eq l.1)
    obtain ⟨_,hz⟩ := hz.resolve_left (fun l => eq l.1)
    by_cases digit : Rd_entry_d i d v
    · exact tf.1.2 u y z (hy.resolve_right (fun r => r.1 digit)).2
        (hz.resolve_right (fun r => r.1 digit)).2
    rcases (hy.resolve_left (fun l => digit l.1)).2 with ⟨yt,uy⟩|⟨ye,x,xt,ux⟩
    · rcases (hz.resolve_left (fun l => digit l.1)).2 with ⟨_,uz⟩|⟨_,x,xt,ux⟩
      · exact vf.1.2 u y z uy uz
      · exact (yt ((vf.1.2 u x y ux uy) ▸ xt)).elim
    · rcases (hz.resolve_left (fun l => digit l.1)).2 with ⟨zt,uz⟩|⟨ze,_,_,_⟩
      · exact (zt ((vf.1.2 u x z ux uz) ▸ xt)).elim
      · exact ye.trans ze.symm
  obtainₛ (via [inject]) G,gf,read := ⟪c ∈ R ↦ z ∈ V | GhTagLayerDispatch(w,R,f,g,i,d,T,F,B,e,c,z)⟫ using J
  case total =>
    intro c cr
    obtain ⟨a,b,af,bf,p⟩ := gh_unpair_real Z idx (rf c cr)
    have ar := fr a af
    have br := fr b bf
    by_cases eq : b = f
    · exact ⟨a,a,ar,b,br,p,.inl ⟨eq,rfl⟩⟩
    by_cases bit : Rd_entry_d i d b
    · obtain ⟨z,zt,az⟩ := tf.2.2 a ar
      exact ⟨z,a,ar,b,br,p,.inr ⟨eq,.inl ⟨bit,az⟩⟩⟩
    obtain ⟨z,zv,az⟩ := vf.2.2 a ar
    by_cases zt : M.mem z T
    · exact ⟨e,a,ar,b,br,p,.inr ⟨eq,.inr ⟨bit,.inr ⟨rfl,z,zt,az⟩⟩⟩⟩
    · exact ⟨z,a,ar,b,br,p,.inr ⟨eq,.inr ⟨bit,.inl ⟨zt,az⟩⟩⟩⟩
  case bound =>
    intro c z cr law
    obtain ⟨a,ar,b,br,p,sz⟩ := law
    rcases sz with ⟨_,rfl⟩|⟨_,⟨_,az⟩|⟨_,⟨_,az⟩|⟨rfl,_,_,_⟩⟩⟩
    · exact tv z (rt z ar)
    · exact tv z (tf.output_mem_of_pairMember az)
    · exact vf.output_mem_of_pairMember az
    · exact ev
  obtainₛ C,colour := ⟪c ∈ R | GhLowTagColour(w,R,f,g,i,d,c)⟫
  have xc s (sr : M.mem s R) (a b : M.Domain) (ar : M.mem a R) (br : M.mem b R)
      (pair : GhCodePair w f g a b s) : M.mem s C ↔ Rd_entry_d i d b := by
    constructor
    · intro sc
      obtain ⟨_,u,ur,v,vr,p,iv⟩ := (colour s).mp sc
      exact (gh_codePair_inj Z idx (rf u ur) (rf v vr) (rf a ar) (rf b br) p pair).2 ▸ iv
    · exact fun ib => (colour s).mpr ⟨sr,a,ar,b,br,pair,ib⟩
  have literal : GhLiteralAnchors (M := M) w R f g G := by
    intro x c xr pair
    exact (read c x).mpr ⟨fr c pair.1,x,xr,f,fr f idx.fst,pair,.inl ⟨rfl,rfl⟩⟩
  refine ⟨G,C,gf,?_,fun a ac => ((colour a).mp ac).1,?_,
    gh_low_tag_colour_clopen Z real idx iw colour,?_,literal⟩
  · intro x xv
    by_cases xt : M.mem x T
    · obtain ⟨a,ar,ax⟩ := to x xt
      obtain ⟨b,pair⟩ := gh_codePair_exists Z real.1 idx (rf a ar) tf'
      have br := fr b pair.1
      exact ⟨b,br,(read b x).mpr ⟨br,a,ar,t,fr t tf',pair,.inr ⟨tne,.inl ⟨it,ax⟩⟩⟩⟩
    · obtain ⟨a,ar,ax⟩ := vo x xv
      obtain ⟨b,pair⟩ := gh_codePair_exists Z real.1 idx (rf a ar) idx.snd
      have br := fr b pair.1
      exact ⟨b,br,(read b x).mpr ⟨br,a,ar,g,fr g idx.snd,pair,.inr ⟨gne,.inr ⟨gnot,.inl ⟨xt,ax⟩⟩⟩⟩⟩
  · have rf' := fr f idx.fst
    obtain ⟨c,pc⟩ := gh_codePair_exists Z real.1 idx idx.fst idx.fst
    exact ⟨c,(xc c (fr c pc.1) f f rf' rf' pc).mpr id'⟩
  · intro c z cz
    obtain ⟨cr,a,ar,b,br,p,code⟩ := (read c z).mp cz
    rw [xc c cr a b ar br p]
    rcases code with ⟨rfl,rfl⟩|⟨_,⟨bit,az⟩|⟨notbit,⟨zt,_⟩|⟨rfl,_,_,_⟩⟩⟩
    · exact iff_of_true id' (rt z ar)
    · exact iff_of_true bit (tf.output_mem_of_pairMember az)
    · exact iff_of_false notbit zt
    · exact iff_of_false notbit et


set_option maxHeartbeats 1800000 in
/-- The lower block can actually be chosen for any OD root in the
generated model. Both carriers are true Jensen layers below Θ. The
lower one retains the seed and the fixed decoder; no readiness of the
larger layer, or bound on the presentation stage, is claimed. -/
theorem gh_actual_clopen_jensen_names {w R f g θ A S x : M.Domain}
    (real : Baire_d J w R) (idx : Kc_index_d J w f g) (th : Theta J R θ)
    (ar : M.MemberSubset A R) (seed : Seed (M := M) A R S)
    (all : ∀ y, La_d S y) (xr : M.mem x R) (od : Od_d x) :
    ∃ β γ T V G C, M.mem β γ ∧ M.mem γ θ ∧ M.IsLimitOrdinal β ∧
      Ja_d (M := M) S β T ∧ Ja_d (M := M) S γ V ∧
      M.TransitiveSet T ∧ M.TransitiveSet V ∧ M.MemberSubset T V ∧
      (∃ st : M.mem S T, GhReadyAt (M := M) S T st) ∧
      GhNativeRootDecoder (M := M) T x decode ∧ GhClopenLayerNames Z w R f g T V G C := by
  let K := ZF.models_kpi_l Z
  obtain ⟨β,T,B,βθ,lim,lev,tf,to,_,_,⟨st,ready⟩,hx,agree⟩ :=
    gh_select_od_limit_test Z real th ar seed all xr od (gh_raw_od_m decode)
      (gh_raw_od_closed decode decode_closed)
  obtain ⟨γ,γθ,βγ⟩ := (gh_theta_limit Z real th).2.2 β βθ
  obtain ⟨V,lev'⟩ := ja_value_exists_l S K γ
  have vlev : Ja_d (M := M) S γ V := ⟨th.1.mem γθ,lev'⟩
  have trT := ja_transitive_l S K seed.transitive lev.2
  have trV := ja_transitive_l S K seed.transitive lev'
  have tm : M.mem T V := ja_mem_l S K βγ lev.2 lev'
  have tv : M.MemberSubset T V := trV T tm
  have rt : M.MemberSubset R T := by
    obtain ⟨p,pr,tc⟩ := seed
    exact trT R (trT S st R (tc.1 p tc.2.1 R ((pr R).mpr (.inr rfl))))
  obtain ⟨F,vf,vo⟩ := ja_below_theta_surjected_by_reals Z real th γθ ar seed vlev
  obtain ⟨G,C,name⟩ := gh_construct_clopen_layer_names Z real idx rt tv
    ⟨T,tm,KP.mem_irrefl_d (ZF.modelsKP Z) T⟩ vf vo tf to
  exact ⟨β,γ,T,V,G,C,βγ,γθ,lim,lev,vlev,trT,trV,tv,⟨st,ready⟩,
    ⟨hx,agree.mpr (gh_decode_at_od Z od)⟩,name⟩

set_option maxHeartbeats 1800000 in
/-- Realize the tagged Jensen frames as an actual source graph. No
presentation decomposition, Martin vote, or stage containing the
lower block is asserted by this source construction. -/
theorem gh_actual_clopen_jensen_graph {w R f g θ A S x : M.Domain}
    (real : Baire_d J w R) (idx : Kc_index_d J w f g) (th : Theta J R θ)
    (ar : M.MemberSubset A R) (seed : Seed (M := M) A R S)
    (all : ∀ y, La_d S y) (xr : M.mem x R) (od : Od_d x) :
    ∃ β γ T V G C E P, M.mem β γ ∧ M.mem γ θ ∧ M.IsLimitOrdinal β ∧
      Ja_d (M := M) S β T ∧ Ja_d (M := M) S γ V ∧
      M.TransitiveSet T ∧ M.MemberSubset T V ∧
      (∃ st : M.mem S T, GhReadyAt (M := M) S T st) ∧
      GhNativeRootDecoder (M := M) T x decode ∧ GhClopenLayerNames Z w R f g T V G C ∧
      M.MemberSubset E R ∧ Wc_map_d R P V G ∧
      (∀ a b u v, Rd_entry_d a u G → Rd_entry_d b v G → (Rd_entry_d a b P ↔ M.mem u v)) ∧
      (∀ a b, Rd_entry_d a b P ↔ M.mem a R ∧ M.mem b R ∧
        ∃ c, GhCodePair w f g a b c ∧ M.mem c E) := by
  obtain ⟨β,γ,T,V,G,C,βγ,γθ,lim,lev,vlev,trT,trV,tv,ready,point,names⟩ :=
    gh_actual_clopen_jensen_names Z real idx th ar seed all xr od
  obtain ⟨E,P,er,_,read,edge,wf⟩ := gh_forward_code Z real idx trV names.function names.onto
  exact ⟨β,γ,T,V,G,C,E,P,βγ,γθ,lim,lev,vlev,trT,tv,ready,point,names,er,wf,edge,read⟩

#print axioms gh_construct_clopen_layer_names
#print axioms gh_actual_clopen_jensen_names
#print axioms gh_actual_clopen_jensen_graph
end UltimateL.Intro.RankMarker

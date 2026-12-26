import UltimateL_WoodinGHUBMSHeight
import YesMetaZFC.SetTheory.LargeCardinal.Demand.MeasureForcingNodes

/-! # From aligned checks to the actual fixed Martin–Solovay tree
Two full copies with the same `ω` and label alphabet have the same finite
word space. An old finite real/label assignment can be read in either
copy. Comparing the local checks therefore compares the actual tree sets,
not just their branches or projections. -/
namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel Internal Descriptive LargeCardinal Stationary
open UltimateL.Sealing
universe u v z
variable {M : Structure.{u}} {N : Structure.{v}} {D : Structure.{z}}
    (Z : M.Models ZF) (W : N.Models ZF) (ZD : D.Models ZF)
    (e : FullMap M D) (g : FullMap N D)
local_alias "K" => ZF.modelsKP Z
local_alias "L" => ZF.modelsKP W
local_alias "KD" => ZF.modelsKP ZD

include Z W ZD in
/-- Match actual finite real and label graphs across two copies with
common ordinal endpoints. This uses no common-witness assumption about
infinite branches. -/
theorem gh_ub_ms_copy_prefix {w Λ : M.Domain} {w' Λ' : N.Domain}
    (hw' : N.IsOmega w')
    (wEq : e.map w = g.map w') (height : e.map Λ = g.map Λ')
    {k s f : M.Domain} (kw : M.mem k w) (sf : Fn0_d k w s) (ff : Fn0_d k Λ f) :
    ∃ k' s' f', N.mem k' w' ∧ Fn0_d k' w' s' ∧ Fn0_d k' Λ' f' ∧
      e.map k = g.map k' ∧ e.map s = g.map s' ∧ e.map f = g.map f' := by
  have gw := image_omega_kp_l g.map g.inj g.full W KD hw'
  have kwD : D.mem (e.map k) (g.map w') := wEq ▸ e.mem.mpr kw
  have hs := (rq_fn_image_l Z ZD e.map e.inj e.full k w s).mp sf
  have hf := (rq_fn_image_l Z ZD e.map e.inj e.full k Λ f).mp ff
  rw [wEq] at hs
  rw [height] at hf
  obtain ⟨k',s',kw',sf',ek,es⟩ :=
    image_finite_function_pull_l W ZD g.map g.inj g.full hw' gw kwD (fn0_function_l KD hs)
  obtain ⟨l,f',_,ff',fk,ef⟩ :=
    image_finite_function_pull_l W ZD g.map g.inj g.full hw' gw kwD (fn0_function_l KD hf)
  have eq := g.inj (fk.trans ek.symm)
  subst l
  exact ⟨k',s',f',kw',fn0_of_function_l L sf',fn0_of_function_l L ff',ek.symm,es.symm,ef.symm⟩

/-- The semantic interface consumed by the finite-node argument:
comparison of the two actual local tests only when the finite
assignments have the same graphs in the common extension. -/
def GhUBMSAlignedChecks
    (w P Q T V idx θ J Λ : M.Domain)
    (w' P' Q' T' V' idx' θ' J' Λ' : N.Domain) : Prop :=
  ∀ {k s f : M.Domain} {k' s' f' : N.Domain}, M.mem k w → N.mem k' w' →
    Fn0_d k w s → Fn0_d k Λ f → Fn0_d k' w' s' → Fn0_d k' Λ' f' →
    e.map k = g.map k' → e.map s = g.map s' → e.map f = g.map f' →
    (Rq_checks_d w P Q T V idx θ J k s f ↔
      Rq_checks_d w' P' Q' T' V' idx' θ' J' k' s' f')

include ZD in
private theorem node_forward
    {w P Q T V idx θ J Λ b : M.Domain}
    {w' P' Q' T' V' idx' θ' J' Λ' b' : N.Domain}
    (hw' : N.IsOmega w')
    (wEq : e.map w = g.map w') (height : e.map Λ = g.map Λ')
    (checks : GhUBMSAlignedChecks e g w P Q T V idx θ J Λ w' P' Q' T' V' idx' θ' J' Λ')
    (rb : M.IsSetRelation (kp_pair_l K) b) (rb' : N.IsSetRelation (kp_pair_l L) b')
    (eb : e.map b = g.map b') :
    Rq_complement_node_d w P Q T V idx θ J Λ b →
      Rq_complement_node_d w' P' Q' T' V' idx' θ' J' Λ' b' := by
  rintro ⟨k,kw,s,f,sf,ff,zp,h⟩
  obtain ⟨k',s',f',kw',sf',ff',ek,es,ef⟩ :=
    gh_ub_ms_copy_prefix Z W ZD e g hw' wEq height kw sf ff
  have zpD := (rq_zip_image_l Z ZD e.map e.inj e.full
    (fn0_function_l K sf).1.1 (fn0_function_l K ff).1.1 rb).mp zp
  rw [es,ef,eb] at zpD
  have zp' := (rq_zip_image_l W ZD g.map g.inj g.full
    (fn0_function_l L sf').1.1 (fn0_function_l L ff').1.1 rb').mpr zpD
  exact ⟨k',kw',s',f',sf',ff',zp',(checks kw kw' sf ff sf' ff' ek es ef).mp h⟩

include ZD in
/-- Over a common checked paired word, equality of the local tests in both
directions gives equality of the actual complement-node predicates. -/
theorem gh_ub_ms_node_congr
    {w P Q T V idx θ J Λ b : M.Domain}
    {w' P' Q' T' V' idx' θ' J' Λ' b' : N.Domain}
    (hw : M.IsOmega w) (hw' : N.IsOmega w')
    (wEq : e.map w = g.map w') (height : e.map Λ = g.map Λ')
    (checks : GhUBMSAlignedChecks e g w P Q T V idx θ J Λ w' P' Q' T' V' idx' θ' J' Λ')
    (rb : M.IsSetRelation (kp_pair_l K) b) (rb' : N.IsSetRelation (kp_pair_l L) b')
    (eb : e.map b = g.map b') :
    Rq_complement_node_d w P Q T V idx θ J Λ b ↔
      Rq_complement_node_d w' P' Q' T' V' idx' θ' J' Λ' b' := by
  refine ⟨node_forward Z W ZD e g hw' wEq height checks rb rb' eb, ?_⟩
  apply node_forward W Z ZD g e hw wEq.symm height.symm _ rb' rb eb.symm
  intro k s f k' s' f' kw kw' sf ff sf' ff' ek es ef
  exact (checks kw' kw sf' ff' sf ff ek.symm es.symm ef.symm).symm

include ZD in
set_option maxHeartbeats 900000 in
/-- Equality of the actual Martin–Solovay tree, not merely equality of
its projection. The finite pair space is obtained from the two alphabets,
so no equality of the pair space or of its word codes is assumed. -/
theorem gh_ub_ms_tree_fixed_of_checks
    {w P Q T V idx θ J Λ Y H S : M.Domain}
    {w' P' Q' T' V' idx' θ' J' Λ' Y' H' S' : N.Domain}
    (hw : M.IsOmega w) (hw' : N.IsOmega w')
    (wEq : e.map w = g.map w') (height : e.map Λ = g.map Λ')
    (pair : M.IsCartesianProduct (kp_pair_l K) Y w Λ)
    (pair' : N.IsCartesianProduct (kp_pair_l L) Y' w' Λ')
    (space : Fseq_space_d (kp_pair_l K) w Y H)
    (space' : Fseq_space_d (kp_pair_l L) w' Y' H')
    (left : ∀ b, M.mem b S ↔ M.mem b H ∧ Rq_complement_node_d w P Q T V idx θ J Λ b)
    (right : ∀ b, N.mem b S' ↔ N.mem b H' ∧ Rq_complement_node_d w' P' Q' T' V' idx' θ' J' Λ' b)
    (checks : GhUBMSAlignedChecks e g w P Q T V idx θ J Λ w' P' Q' T' V' idx' θ' J' Λ') :
    e.map S = g.map S' := by
  have ew := image_omega_kp_l e.map e.inj e.full Z KD hw
  have gw := image_omega_kp_l g.map g.inj g.full W KD hw'
  have eY := image_product_l (hEN:=ZD.1) (hPN:=KP.exists_pair KD) e.map e.inj e.full pair
  have gY := image_product_l (hEN:=ZD.1) (hPN:=KP.exists_pair KD) g.map g.inj g.full pair'
  rw [wEq,height] at eY
  have sameY := ZD.1.eq_of_same_members (e.map Y) (g.map Y') fun x => (eY x).trans (gY x).symm
  have eH := image_fseq_l Z ZD e.map e.inj e.full hw ew space
  have gH := image_fseq_l W ZD g.map g.inj g.full hw' gw space'
  rw [wEq,sameY] at eH
  have sameH := ZD.1.eq_of_same_members (e.map H) (g.map H') fun x => (eH x).trans (gH x).symm
  have rel b (bh : M.mem b H) : M.IsSetRelation (kp_pair_l K) b := by
    obtain ⟨_,_,fn⟩ := (space b).mp bh
    exact fn.1.1
  have rel' b (bh : N.mem b H') : N.IsSetRelation (kp_pair_l L) b := by
    obtain ⟨_,_,fn⟩ := (space' b).mp bh
    exact fn.1.1
  apply ZD.1.eq_of_same_members (e.map S) (g.map S')
  intro x
  constructor
  · intro xs
    obtain ⟨b,bs,rfl⟩ := (e.full S x).mp xs
    obtain ⟨bh,node⟩ := (left b).mp bs
    obtain ⟨b',bh',eq⟩ := (g.full H' (e.map b)).mp (sameH ▸ e.mem.mpr bh)
    have agree := gh_ub_ms_node_congr Z W ZD e g hw hw' wEq height checks (rel b bh) (rel' b' bh') eq.symm
    exact eq ▸ g.mem.mpr ((right b').mpr ⟨bh',agree.mp node⟩)
  · intro xs
    obtain ⟨b',bs',rfl⟩ := (g.full S' x).mp xs
    obtain ⟨bh',node⟩ := (right b').mp bs'
    obtain ⟨b,bh,eq⟩ := (e.full H (g.map b')).mp (sameH.symm ▸ g.mem.mpr bh')
    have agree := gh_ub_ms_node_congr Z W ZD e g hw hw' wEq height checks (rel b bh) (rel' b' bh') eq
    exact eq ▸ e.mem.mpr ((left b).mpr ⟨bh,agree.mpr node⟩)

#print axioms gh_ub_ms_copy_prefix
#print axioms gh_ub_ms_node_congr
#print axioms gh_ub_ms_tree_fixed_of_checks
end UltimateL.Intro.RankMarker

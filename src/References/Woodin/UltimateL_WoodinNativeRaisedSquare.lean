import UltimateL_WoodinCriticalStageJoin
import UltimateL_CommonOuter
import YesMetaZFC.Model.Forcing.Stage.Extension
import YesMetaZFC.Model.Forcing.Stage.NameMap.Identity

/-! # The realized cut enters the raised native extension

Factor the realized target cut through a transitive ground rank containing
its actual set range. Lift to the restriction of the very same upper
generic, and then along the literal prefix map. This constructs the right
forcing leg in that native raised extension, preserving every target-cut
name through the actual tail. -/

namespace UltimateL.Intro.WeakCollapse
open YesMetaZFC.SetTheory
open Definitional.Project InnerModel Internal
open YesMetaZFC.Model.Forcing.Internal
open UltimateL.Sealing UltimateL.CaptureModel

universe u v w
variable {M : Structure.{u}} {K : Structure.{v}} {D : Structure.{w}}

/-- The realized target need only have a set range in an accessible
transitive rank; no full map on the original ordinary ground is needed. -/
theorem realized_cut_into_native_rank (b : FullMap K M) {R T : M.Domain}
    (range : ∀ y, M.mem y R ↔ ∃ x, b.map x = y)
    (tr : M.TransitiveSet T) (hRT : M.mem R T) (nt : Nonempty {x // M.mem x T}) :
    let L := rt_model_l T nt
    ∃ (a : FullMap K L) (r : L.Domain),
      r.val = R ∧ (∀ x, (a.map x).val = b.map x) ∧
        ∀ y, L.mem y r ↔ ∃ x, a.map x = y := by
  intro L
  let f (x : K.Domain) : L.Domain := ⟨b.map x,tr R hRT _ ((range _).mpr ⟨x,rfl⟩)⟩
  let a : FullMap K L := ⟨f,fun _ _ e => b.inj (congrArg Subtype.val e),fun x y => by
    change M.mem y.val (b.map x) ↔ ∃ c, K.mem c x ∧ f c = y
    exact (b.full x y.val).trans (exists_congr fun c =>
      and_congr_right fun _ => ⟨fun eq => Subtype.ext eq,fun eq => congrArg Subtype.val eq⟩)⟩
  refine ⟨a,⟨R,hRT⟩,rfl,fun _ => rfl,fun y => ?_⟩
  exact (range y.val).trans (exists_congr fun x => ⟨fun eq => Subtype.ext eq,fun eq => congrArg Subtype.val eq⟩)

section Lift
variable (ZK : K.Models ZF) (ZD : D.Models ZF) (a : FullMap K D)
variable {P R : K.Domain} (O : Cond_order_d K P R P)
variable {Q U F : D.Domain} (L : Cond_order_d D Q U Q)
variable {G : D.Domain → Prop} (generic : Generic_d D Q U Q G)
local_alias "H" => fun p => D.mem p (a.map P) ∧ G p
local_alias "S" => extension_l K ZK P R P (H ∘ a.map)
local_alias "B" => extension_l D ZD Q U Q G

include O L generic in
/-- Compute the checked right forcing leg in the actual raised native
extension. Arbitrary evaluated target-cut names are carried to the upper
stage as their original ground images, not just via a ground square. -/
theorem realized_cut_raised_extension
    {X : D.Domain} (range : ∀ y, D.mem y X ↔ ∃ x, a.map x = y)
    (reg : Reg_embed_d D (a.map P) (a.map R) (a.map P) Q U Q F)
    (edge : ∀ p q, Entry_d D p q F ↔ D.mem p (a.map P) ∧ p = q)
    (j : K.Domain → S.Domain) (jg : ∀ x, Gval_d K P R P (H ∘ a.map) x (j x)) :
    Generic_d K P R P (H ∘ a.map) ∧
    ∃ (b : FullMap D B) (right : FullMap S B),
      (∀ x, Gval_d D Q U Q G x (b.map x)) ∧
      (∀ x, right.map (j x) = b.map (a.map x)) ∧
      ∀ τ x, Qval_d K P R P (H ∘ a.map) τ x → Qval_d D Q U Q G (a.map τ) (right.map x) := by
  have same : Pull_generic_d D F G = H := by
    funext p
    apply propext
    exact ⟨fun ⟨q,pq,gq⟩ => let ⟨hp,eq⟩ := (edge p q).mp pq; ⟨hp,eq.symm ▸ gq⟩,
      fun ⟨hp,gp⟩ => ⟨p,(edge p p).mpr ⟨hp,rfl⟩,gp⟩⟩
  have lo := image_cond_order_l (ZF.modelsKP ZK) ZD.1 a.map a.inj a.full O
  have inh := reg.pull_inhabited_l lo ZD generic
  have h : Generic_d D (a.map P) (a.map R) (a.map P) H :=
    same ▸ reg_generic_l lo L ZD reg generic inh
  let A := extension_l D ZD (a.map P) (a.map R) (a.map P) H
  have native := h.ground_pull_l (ZF.modelsKP ZK) ZD.1 a.map a.inj a.full
  obtain ⟨p,hp⟩ := h.inhabited
  obtain ⟨l,lc,_,_⟩ := check_map_l lo ZD h hp
  have lg x := (gval_check_map_l lo ZD h hp l lc x (l x)).mpr rfl
  obtain ⟨i,comm,eval⟩ := common_lift_of_set_range ZK ZD a O h range j jg l lg
  have lift := stage_extension_l lo L ZD reg generic inh
  rw [same] at lift
  obtain ⟨v,pres,vf,vi⟩ := lift
  let u : FullMap A B := ⟨v,vi,vf⟩
  have keep x τ (vτ : Qval_d D (a.map P) (a.map R) (a.map P) H τ x) :=
    pres x τ τ vτ (nmap_identity_l ZD (fun p q => (edge p q).trans (and_congr_right fun _ => eq_comm)) (qval_name_l vτ))
  obtain ⟨q,hq⟩ := generic.inhabited
  obtain ⟨b,bc,bf,bi⟩ := check_map_l L ZD generic hq
  let k : FullMap D B := ⟨b,bi,bf⟩
  have bg x := (gval_check_map_l L ZD generic hq b bc x (b x)).mpr rfl
  have commute x : u.map (l x) = k.map x := by
    obtain ⟨d,τ,hd,ck,w⟩ := lg x
    have val : Gval_d D Q U Q G x (u.map (l x)) := ⟨d,τ,hd.2,ck,keep _ _ w⟩
    exact val.unique_l L ZD generic (bg x)
  refine ⟨native,k,i.composed u,bg,fun x => ?_,fun τ x vx => keep _ _ (eval τ x vx)⟩
  exact (congrArg u.map (comm x)).trans (commute (a.map x))

#print axioms realized_cut_into_native_rank
#print axioms realized_cut_raised_extension
end Lift

section JoinSeed
variable {N : Structure.{v}} {E : Structure.{w}}
variable {CM : M.Models ZFC} {CN : N.Models ZFC}
local_alias "Z" => ZFC.models_zf_l CM
local_alias "I" => kp_pair_l (ZF.modelsKP Z)
variable {δ T X V : M.Domain} {s W π σ : N.Domain} {j₀ c : M.Domain → N.Domain}
variable (seed : UltimateL.CaptureModel.Seed CM CN δ T j₀ s)
variable (cut : UltimateL.CaptureModel.CutCopy M N T j₀ s W π σ c)
variable (sc : UltimateL.Intro.SupercompactAt I δ) (rank : V_d I δ V) (vt : M.mem V T)
variable (nT : Nonempty {x // M.mem x T}) (nJ : Nonempty {x // N.mem x (j₀ T)})
variable (nX : Nonempty {x // N.mem x (j₀ X)})
local_alias "D₀" => rt_model_l T nT
local_alias "J₀" => rt_model_l (j₀ T) nJ
local_alias "K₀" => rt_model_l (j₀ X) nX

include cut sc rank vt in
/-- Compute the actual elementary right square *above* the common
lower stage, in the raised native quotient. The codomain is only the
extension of the chosen common cut, not the original universe. -/
theorem join_seed_checked_right_into_raised_native
    (ZD : (D₀).Models ZF) (ZJ : (J₀).Models ZF) (ZK : (K₀).Models ZF)
    (ZE : E.Models ZF)
    (tt : N.TransitiveSet (j₀ T)) (tr : N.TransitiveSet (j₀ X)) (tX : N.mem (j₀ T) (j₀ X))
    (b : FullMap D₀ K₀) (bval : ∀ x, (b.map x).val = c x.val)
    (a : FullMap K₀ E) {M₀ : E.Domain} (range : ∀ y, E.mem y M₀ ↔ ∃ x, a.map x = y)
    {P R : (D₀).Domain} (O : Cond_order_d D₀ P R P)
    (pV : M.mem P.val V) (rV : M.mem R.val V)
    (smallP : M.CardinalLess I P.val δ)
    {A₀ : M.Domain} (pow : M.IsPowerSetOf A₀ P.val) (atT : M.mem A₀ T)
    (smallA : M.CardinalLess I A₀ δ)
    {Q U F : E.Domain} (L : Cond_order_d E Q U Q)
    (regular : Reg_embed_d E (a.map (b.map P)) (a.map (b.map R)) (a.map (b.map P)) Q U Q F)
    (edge : ∀ p q, Entry_d E p q F ↔ E.mem p (a.map (b.map P)) ∧ p = q)
    {Gβ : E.Domain → Prop} (beta : Generic_d E Q U Q Gβ) :
    let u := actual_image_rank_inclusion nJ nX tX tt tr
    let jt : (D₀).Domain → (J₀).Domain :=
      fun x => ⟨j₀ x.val,(Elementary.mem seed.el x.val T).mpr x.property⟩
    let H := fun p => E.mem (a.map p) (a.map (b.map P)) ∧ Gβ (a.map p)
    let G := H ∘ b.map
    let H' := Em_generic_d jt G
    let Source := extension_l D₀ ZD P R P G
    let Target := extension_l J₀ ZJ (jt P) (jt R) (jt P) H'
    let Raised := extension_l E ZE Q U Q Gβ
    Generic_d J₀ (jt P) (jt R) (jt P) H' ∧
    ∃ (move : Source.Domain → Target.Domain) (right : FullMap Target Raised)
      (d : (D₀).Domain → Source.Domain) (k : FullMap E Raised),
      Elementary Source Target move ∧
      (∀ x, Gval_d D₀ P R P G x (d x)) ∧
      (∀ y, Gval_d E Q U Q Gβ y (k.map y)) ∧
      (∀ x, right.map (move (d x)) = k.map (a.map (u.map (jt x)))) ∧
      (∀ τ x, Qval_d D₀ P R P G τ x → Qval_d J₀ (jt P) (jt R) (jt P) H' (jt τ) (move x)) ∧
      ∀ t x, Qval_d J₀ (jt P) (jt R) (jt P) H' t x →
        Qval_d E Q U Q Gβ (a.map (u.map t)) (right.map x) := by
  intro u jt H G H' Source Target Raised
  let H₁ := fun p => E.mem p (a.map (b.map P)) ∧ Gβ p
  have same : Pull_generic_d E F Gβ = H₁ := by
    funext p
    apply propext
    exact ⟨fun ⟨q,pq,gq⟩ => let ⟨hp,eq⟩ := (edge p q).mp pq; ⟨hp,eq.symm ▸ gq⟩,
      fun ⟨hp,gp⟩ => ⟨p,(edge p p).mpr ⟨hp,rfl⟩,gp⟩⟩
  have OK := image_cond_order_l (ZF.modelsKP ZD) ZK.1 b.map b.inj b.full O
  have OE := image_cond_order_l (ZF.modelsKP ZK) ZE.1 a.map a.inj a.full OK
  have hE : Generic_d E (a.map (b.map P)) (a.map (b.map R)) (a.map (b.map P)) H₁ :=
    same ▸ reg_generic_l OE L ZE regular beta (regular.pull_inhabited_l OE ZE beta)
  have hK : Generic_d K₀ (b.map P) (b.map R) (b.map P) H :=
    hE.ground_pull_l (ZF.modelsKP ZK) ZE.1 a.map a.inj a.full
  obtain ⟨generic,move,inc,el,mv,iv,d,e,f,dg,eg,fg,ds,es,checked⟩ :=
    join_relativized_lower_stage seed cut sc rank vt nT nJ nX ZD ZJ ZK tt tr tX b bval
      O pV rV pV smallP pow atT smallA hK
  obtain ⟨_,k,w,kg,comm,eval⟩ := realized_cut_raised_extension ZK ZE a OK L beta range regular edge f fg
  refine ⟨generic,move,inc.composed w,d,k,el,dg,kg,fun x => ?_,mv,fun t x vx => ?_⟩
  · exact (congrArg w.map (checked x)).trans (comm (u.map (jt x)))
  · exact eval _ _ (iv t x vx)

#print axioms join_seed_checked_right_into_raised_native
end JoinSeed

end UltimateL.Intro.WeakCollapse

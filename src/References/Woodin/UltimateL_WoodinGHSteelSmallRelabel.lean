import YesMetaZFC.SetTheory.InnerModel.Recursion.Graph
import YesMetaZFC.Model.Forcing.Stage.Transport
import YesMetaZFC.Model.Forcing.Boolean.DenseGround
import YesMetaZFC.Model.Forcing.Boolean.DenseMap

/-! Literal recoding of any positive small forcing into a subset of a
specified native ordinal (in applications a checked ground ordinal).
The supplied internal injection is the actual condition graph. -/
namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel
universe u
variable {M : Structure.{u}}

/-- The image order, actual image generic and name evaluations all use
the original injection. No greatest condition or abstract poset
isomorphism hypothesis is required. -/
theorem gh_steel_relabel_small_data (Z : M.Models ZF) {Q T κ f : M.Domain}
    (O : Cond_order_d M Q T Q)
    (small : M.IsSetInjectionFromTo (kp_pair_l (ZF.modelsKP Z)) f Q κ)
    {G : M.Domain → Prop} (gen : Generic_d M Q T Q G) :
    ∃ A S H, M.MemberSubset A κ ∧
      (∀ x, M.mem x A ↔ ∃ p, M.mem p Q ∧ Entry_d M p x f) ∧
      M.IsSetBijectionFromTo (kp_pair_l (ZF.modelsKP Z)) f Q A ∧
      Cond_order_d M A S A ∧ Reg_embed_d M Q T Q A S A f ∧
      (∀ v, M.mem v S → ∃ x y, KPair_d M v x y) ∧
      (∀ x y, Entry_d M x y S ↔ ∃ p q, Entry_d M p x f ∧ Entry_d M q y f ∧ Entry_d M p q T) ∧
      Generic_d M A S A H ∧ (∀ p x, Entry_d M p x f → (H x ↔ G p)) ∧
      ∃ e : (extension_l M Z Q T Q G).Domain → (extension_l M Z A S A H).Domain,
        (∀ a s t, Qval_d M Q T Q G s a → Nmap_d M f s t → Qval_d M A S A H t (e a)) ∧
        (∀ a b, a ∈ b ↔ e a ∈ e b) ∧ Function.Injective e ∧ Function.Surjective e ∧
        ∀ x a, Gval_d M Q T Q G x a ↔ Gval_d M A S A H x (e a) := by
  let I := kp_pair_l (ZF.modelsKP Z)
  obtain ⟨A,range⟩ := ZF.exists_range_of_setFunction Z I small.1.1 small.1.2.1
  have sub : M.MemberSubset A κ := by
    intro x hx
    obtain ⟨p,px⟩ := (range x).mp hx
    exact small.1.output_mem_of_pairMember px
  have r x : M.mem x A ↔ ∃ p, M.mem p Q ∧ Entry_d M p x f :=
    ⟨fun hx => by
      obtain ⟨p,px⟩ := (range x).mp hx
      exact ⟨p,small.1.input_mem_of_pairMember px,px⟩,
     fun ⟨p,_,px⟩ => (range x).mpr ⟨p,px⟩⟩
  have bij : M.IsSetBijectionFromTo I f Q A := by
    refine ⟨⟨⟨small.1.1,small.1.2.1,?_⟩,small.2⟩,fun x hx => (r x).mp hx⟩
    intro p hp
    obtain ⟨x,_,px⟩ := small.1.2.2 p hp
    exact ⟨x,(range x).mpr ⟨p,px⟩,px⟩
  obtain ⟨S,clean,edges,L,emb⟩ := order_transport_l Z O bij
  obtain ⟨inv,bi,rev⟩ := ZF.exists_inverseBijectionWithPairs Z I bij
  have nz {x X} (hx : M.mem x X) : x ≠ X :=
    fun eq => KP.mem_irrefl_d (ZF.modelsKP Z) X (eq ▸ hx)
  have denseInv : Dmap_d A S A Q T Q inv := by
    refine dmap_of_order_l O (fun p hp _ => (bi.1.1.2.2 p hp).imp fun _ h => h.2)
      ?_ bi.1.1.1.2 ?_ ?_
    · intro x p xp
      have hx := bi.1.1.input_mem_of_pairMember xp
      have hp := bi.1.1.output_mem_of_pairMember xp
      exact ⟨⟨hx,nz hx⟩,hp,nz hp⟩
    · intro x y p q xp yq
      exact (emb.order p q x y ((rev x p).mp xp) ((rev y q).mp yq)).symm
    · intro p hp _
      obtain ⟨x,_,xp⟩ := bi.2 p hp
      exact ⟨x,p,xp,O.refl p hp⟩
  let H := Pull_generic_d M inv G
  obtain ⟨b,bG⟩ := gen.inhabited
  obtain ⟨v,_,vb⟩ := bi.2 b (gen.proper b bG).1
  have hH : Generic_d M A S A H :=
    reg_generic_l L O Z (denseInv.regular_l O) gen ⟨v,b,vb,bG⟩
  have same p x (px : Entry_d M p x f) : H x ↔ G p := by
    constructor
    · rintro ⟨q,xq,gq⟩
      exact (bij.1.2 q p x ((rev x q).mp xq) px) ▸ gq
    · intro gp
      exact ⟨p,(rev x p).mpr px,gp⟩
  have pull : Pull_generic_d M f H = G := funext fun p => propext
    ⟨fun ⟨x,px,hx⟩ => (same p x px).mp hx,fun gp => by
      obtain ⟨x,px⟩ := emb.total p (gen.proper p gp).1 (gen.proper p gp).2
      exact ⟨x,px,(same p x px).mpr gp⟩⟩
  have dense x (hx : M.mem x A) : ∃ p y, Entry_d M p y f ∧ Entry_d M y x S := by
    obtain ⟨p,_,px⟩ := bij.2 x hx
    exact ⟨p,x,px,L.refl x hx⟩
  have regular : Reg_map_d M Q T Q A S A f := emb
  have ev := regular.dense_ground_values_l Z O L emb.functional hH
    (show H v from ⟨b,vb,bG⟩) (fun x hx => dense x hx.1)
  rw [pull] at ev
  exact ⟨A,S,H,sub,r,bij,L,emb,clean,edges,hH,same,ev⟩

/-- Same exact range, order and generic, with explicit evaluation along f. -/
theorem gh_steel_relabel_small_values (Z : M.Models ZF) {Q T κ f : M.Domain}
    (O : Cond_order_d M Q T Q)
    (small : M.IsSetInjectionFromTo (kp_pair_l (ZF.modelsKP Z)) f Q κ)
    {G : M.Domain → Prop} (gen : Generic_d M Q T Q G) :
    ∃ A S H, M.MemberSubset A κ ∧
      (∀ x, M.mem x A ↔ ∃ p, M.mem p Q ∧ Entry_d M p x f) ∧
      M.IsSetBijectionFromTo (kp_pair_l (ZF.modelsKP Z)) f Q A ∧
      Cond_order_d M A S A ∧ Reg_embed_d M Q T Q A S A f ∧
      Generic_d M A S A H ∧ (∀ p x, Entry_d M p x f → (H x ↔ G p)) ∧
      ∃ e : (extension_l M Z Q T Q G).Domain → (extension_l M Z A S A H).Domain,
        (∀ a s t, Qval_d M Q T Q G s a → Nmap_d M f s t → Qval_d M A S A H t (e a)) ∧
        (∀ a b, a ∈ b ↔ e a ∈ e b) ∧ Function.Injective e ∧ Function.Surjective e ∧
        ∀ x a, Gval_d M Q T Q G x a ↔ Gval_d M A S A H x (e a) := by
  obtain ⟨A,S,H,sub,r,bij,L,emb,_,_,hH,same,ev⟩ := gh_steel_relabel_small_data Z O small gen
  exact ⟨A,S,H,sub,r,bij,L,emb,hH,same,ev⟩

/-- Exact small-forcing relabeling interface for the two-step size
bound. Each generic condition and every checked parameter are
preserved. -/
theorem gh_steel_relabel_small_l (Z : M.Models ZF) {Q T κ f : M.Domain}
    (O : Cond_order_d M Q T Q)
    (small : M.IsSetInjectionFromTo (kp_pair_l (ZF.modelsKP Z)) f Q κ)
    {G : M.Domain → Prop} (gen : Generic_d M Q T Q G) :
    ∃ A S H, M.MemberSubset A κ ∧ Cond_order_d M A S A ∧ Generic_d M A S A H ∧
      (∀ p x, Entry_d M p x f → (H x ↔ G p)) ∧
      Miso_over_d (extension_l M Z Q T Q G) (extension_l M Z A S A H)
        (Gval_d M Q T Q G) (Gval_d M A S A H) := by
  obtain ⟨A,S,H,sub,_,_,L,_,g,same,e,_,mem,inj,onto,over⟩ :=
    gh_steel_relabel_small_values Z O small gen
  exact ⟨A,S,H,sub,L,g,same,e,mem,inj,onto,over⟩

/-- Both native set bounds are literal: the condition set is a subset
of κ and its relation is a subset of the actual Cartesian square κ×κ.
This is the interface for collecting set-many ordinal-coded orders
without quantifying over arbitrary fresh sets or relation graphs. -/
theorem gh_steel_relabel_small_bounded (Z : M.Models ZF) {Q T κ f K : M.Domain}
    (O : Cond_order_d M Q T Q)
    (small : M.IsSetInjectionFromTo (kp_pair_l (ZF.modelsKP Z)) f Q κ)
    (prod : M.IsCartesianProduct (kp_pair_l (ZF.modelsKP Z)) K κ κ)
    {G : M.Domain → Prop} (gen : Generic_d M Q T Q G) :
    ∃ A S H, M.MemberSubset A κ ∧ M.MemberSubset S K ∧
      Cond_order_d M A S A ∧ Generic_d M A S A H ∧
      (∀ p x, Entry_d M p x f → (H x ↔ G p)) ∧
      Miso_over_d (extension_l M Z Q T Q G) (extension_l M Z A S A H)
        (Gval_d M Q T Q G) (Gval_d M A S A H) := by
  obtain ⟨A,S,H,sub,_,bij,L,_,clean,edges,g,same,e,_,mem,inj,onto,over⟩ :=
    gh_steel_relabel_small_data Z O small gen
  have relation : M.MemberSubset S K := by
    intro v hv
    obtain ⟨x,y,xy⟩ := clean v hv
    obtain ⟨p,q,px,qy,_⟩ := (edges x y).mp ⟨v,xy,hv⟩
    exact (prod v).mpr ⟨x,sub x (bij.1.1.output_mem_of_pairMember px),
      y,sub y (bij.1.1.output_mem_of_pairMember qy),xy⟩
  exact ⟨A,S,H,sub,relation,L,g,same,e,mem,inj,onto,over⟩

end UltimateL.Intro.RankMarker

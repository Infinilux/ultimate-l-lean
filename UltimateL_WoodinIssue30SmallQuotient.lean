import UltimateL_WoodinIssue30BadReal

/-!
# Issue 30: a genuinely small second forcing

The quotient of the stationary tower by the actual collapse filter
has a dense subset of size at most the checked δ. Restrict the order
to that subset. The new forcing itself now has size at most δ, and
its extension is isomorphic to the given tower extension over all
original checked parameters.
-/
namespace UltimateL.Intro.WeakCollapse
open YesMetaZFC.SetTheory
open Definitional.Project InnerModel Internal Descriptive LargeCardinal Stationary
open YesMetaZFC.Model.Forcing.Internal
open UltimateL.Sealing
universe u
variable {M : Structure.{u}} (C : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l C
local_alias "I" => kp_pair_l (ZF.modelsKP Z)


theorem issue30_dense_restrict (z : M.Models ZF)
    {Q T A : M.Domain} (O : Cond_order_d M Q T Q)
    {G : M.Domain → Prop} (gen : Generic_d M Q T Q G) (dense : Dense_set_d M Q T Q A) :
    ∃ R H, Cond_order_d M A R A ∧ Generic_d M A R A H ∧
      Miso_over_d (extension_l M z A R A H) (extension_l M z Q T Q G)
        (Gval_d M A R A H) (Gval_d M Q T Q G) := by
  let J := kp_pair_l (ZF.modelsKP z)
  letₛ R := ⟪p, q ∈ A | entry_sat_l(p,q,T)⟫ using J with _rgraph, r
  have sub x (hx : M.mem x A) := (dense.1 x hx).1
  have o : Cond_order_d M A R A :=
    ⟨fun p hp => (r p p).mpr ⟨hp,hp,O.refl p (sub p hp)⟩,
      fun a b c ha hb hc ab bc => (r a c).mpr ⟨ha,hc,O.trans a b c (sub a ha) (sub b hb)
        (sub c hc) ((r a b).mp ab).2.2 ((r b c).mp bc).2.2⟩,
      fun a _ ar => (KP.mem_irrefl_d (ZF.modelsKP z) A ((r a A).mp ar).2.1).elim⟩
  letₛ F := ⟪p, q ∈ A | q = p⟫ using J with _fgraph, f
  have m : Dmap_d A R A Q T Q F := by
    apply dmap_of_order_l O
    · exact fun p hp _ => ⟨p,(f p p).mpr ⟨hp,hp,rfl⟩⟩
    · intro p x px
      obtain ⟨hp,hx,_⟩ := (f p x).mp px
      exact ⟨⟨hp,fun eq => KP.mem_irrefl_d (ZF.modelsKP z) A (eq ▸ hp)⟩,dense.1 x hx⟩
    · exact fun p x y px py => ((f p x).mp px).2.2.trans ((f p y).mp py).2.2.symm
    · intro p q x y px qy
      obtain ⟨hp,_,rfl⟩ := (f p x).mp px
      obtain ⟨hq,_,rfl⟩ := (f q y).mp qy
      exact ⟨fun pq => (r x y).mpr ⟨hp,hq,pq⟩,fun pq => ((r x y).mp pq).2.2⟩
    · intro x hx ne
      obtain ⟨p,hp,pa⟩ := dense.2 x hx ne
      exact ⟨p,p,(f p p).mpr ⟨pa,pa,rfl⟩,hp.2.2⟩
  obtain ⟨b,hb⟩ := gen.inhabited
  have hit := (m.regular_l O).dense_hit_l z O gen hb (fun q hq => m.dense q hq.1 hq.2.1)
  exact ⟨R,_,o,reg_generic_l o O z (m.regular_l O) gen hit,m.ground_l z o O gen⟩

theorem issue30_tower_size {w δ W Q : M.Domain} (hw : M.IsOmega w)
    (wd : Woodin_d I δ) (rank : V_d I δ W) (carrier : Ct_carrier_d I w W Q) :
    M.CardinalLessOrEqual I Q δ := by
  obtain ⟨w',_,hw',above,reg,strong,_,_⟩ := wd
  have eq := hw'.eq_l Z.1 hw
  subst w'
  obtain ⟨f,bf⟩ := ZFC.inaccessible_enumeration_l I C hw above reg strong rank
  obtain ⟨i,inj⟩ := ZF.exists_inclusionInjection Z I (source:=Q) (target:=W)
    (fun a ha => ((carrier a).mp ha).1.1)
  obtain ⟨k,ik⟩ := ZF.ordinal_image_bound_l I Z reg.isCardinal.1
    (ZF.exists_inclusionInjection Z I (fun _ h => h)) bf.1.1 bf.2
  exact ZF.exists_compositionInjection Z I inj ik

set_option maxHeartbeats 1200000 in
theorem issue30_second_forcing
    {w δ W Q T P V b : M.Domain} (hw : M.IsOmega w)
    (wd : Woodin_d I δ) (rank : V_d I δ W) (carrier : Ct_carrier_d I w W Q)
    (O : Cond_order_d M Q T Q) (o : Cond_order_d M P V P)
    {G : M.Domain → Prop} (g : Generic_d M Q T Q G) (gb : G b)
    (i : M.Domain → (extension_l M Z Q T Q G).Domain)
    (ii : Function.Injective i)
    (ifull : ∀ d y, y ∈ i d ↔ ∃ x, M.mem x d ∧ i x = y)
    (ic : ∀ d t, Check_d M b d t → Qval_d M Q T Q G t (i d))
    {Y : (extension_l M Z Q T Q G).Domain}
    (sub : (extension_l M Z Q T Q G).MemberSubset Y (i P))
    (small : Generic_d M P V P (fun p => i p ∈ Y)) :
    let H := fun p => i p ∈ Y
    let F := extension_l M Z P V P H
    let ZF₀ := preserves_zf_l o Z small
    ∃ k : M.Domain → F.Domain, Function.Injective k ∧
      (∀ d y, F.mem y (k d) ↔ ∃ u, M.mem u d ∧ k u = y) ∧
      (∀ d, Gval_d M P V P H d (k d)) ∧
      ∃ A R L, Cond_order_d F A R A ∧
        F.CardinalLessOrEqual (kp_pair_l (ZF.modelsKP ZF₀)) A (k δ) ∧
        Generic_d F A R A L ∧
        Miso_over_d (extension_l F ZF₀ A R A L) (extension_l M Z Q T Q G)
          (fun d => Gval_d F A R A L (k d)) (Gval_d M Q T Q G) := by
  have size := issue30_tower_size C hw wd rank carrier
  obtain ⟨τ,_,ty⟩ := value_name_l Y
  obtain ⟨_,_,k,ki,kf,_,kg,_,_,_,A,_,od,gd,_,_,dense,sm,iso⟩ :=
    cr_shell_quotient_l Z O o (v_ordinal_l I rank) size g gb i ii ifull ic ty sub small
  obtain ⟨R,L,ord,gen,over⟩ := issue30_dense_restrict (preserves_zf_l o Z small) od gd dense
  exact ⟨k,ki,kf,kg,A,R,L,ord,sm,gen,(over.comp_l k).trans_l iso⟩

#print axioms issue30_dense_restrict
#print axioms issue30_tower_size
#print axioms issue30_second_forcing
end UltimateL.Intro.WeakCollapse

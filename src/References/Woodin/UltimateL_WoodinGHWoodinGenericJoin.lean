import YesMetaZFC.SetTheory.InnerModel.Recursion.Graph
import YesMetaZFC.SetTheory.Boolean.CompleteHom
import YesMetaZFC.Model.Forcing.Truth.Definability

/-! A generic on the actual native complete Boolean algebra, not its
regular-open completion, hits an internal supremum exactly when it
hits a member of the same internally coded subfamily. -/
namespace UltimateL.Intro.RankMarker.WoodinProduct.Hod
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project BooleanZF InnerModel
universe u
variable {N : Structure.{u}} (V : N.Models ZF)
local_alias "I" => kp_pair_l (ZF.modelsKP V)

theorem generic_join {B O z A b : N.Domain} (alg : Cba_d I B O z)
    (sub : N.MemberSubset A B) (sup : Bsup_d I B O A b)
    {G : N.Domain → Prop} (gen : Generic_d N B O z G) :
    G b ↔ ∃ a, N.mem a A ∧ G a := by
  classical
  constructor
  · intro bg
    obtainₛ D,rd := ⟪t ∈ B | ∃ a ∈ A, Entry_d(t,a,O)⟫
    have dense : Dense_d N B O z (fun t => N.mem t D) b := by
      intro q hq
      apply Classical.byContradiction
      intro fail
      obtain ⟨n,neg⟩ := alg.imp q z hq.1 alg.bot_mem
      have upper (a) (aa : N.mem a A) : N.PairMember I a n O := by
        obtain ⟨m,meet⟩ := alg.meet a q (sub a aa) hq.1
        obtain ⟨ma,mq⟩ := meet_bounds_d I alg.order meet
        have eq : m=z := by
          apply Classical.byContradiction
          intro ne
          exact fail ⟨m,⟨meet.1,ne,mq⟩,(rd m).mpr ⟨meet.1,a,aa,ma⟩⟩
        exact (neg.adjoint_l I alg.order (sub a aa) meet).mpr (eq ▸ alg.order.refl z alg.bot_mem)
      have bn := sup.2.2 n neg.1 upper
      have qn := alg.order.trans q b n hq.1 sup.1 neg.1 hq.2.2 bn
      exact hq.2.1 (alg.toBoolean_d.disjoint_l I hq.1 hq.1 neg (alg.order.refl q hq.1) qn)
    obtain ⟨q,qg,qd⟩ := gen.meets b bg D dense
    obtain ⟨_,a,aa,qa⟩ := (rd q).mp qd
    exact ⟨a,aa,gen.upward q a qg (sub a aa) qa⟩
  · rintro ⟨a,aa,ag⟩
    exact gen.upward a b ag sup.1 (sup.2.1 a aa)

#print axioms generic_join
end UltimateL.Intro.RankMarker.WoodinProduct.Hod

import RouteAEnvelope
import YesMetaZFC.SetTheory.InnerModel.Relative.TruthSyntax

namespace UltimateL.RouteA
open YesMetaZFC.SetTheory Definitional.Project InnerModel InnerModel.Relative Internal
universe u
variable {M : Structure.{u}}

def JensenCert (S a Y W : M.Domain) : Prop :=
  (rc_value_s ja_op_s).matrix.toUnarySchema.denote (((ja_env_l S).push a).push Y) W

theorem jensen_exact_witness (S a Y : M.Domain) :
    Ja_value_d S a Y ↔ ∃ W, JensenCert S a Y W :=
  (rc_value_s ja_op_s).sat_l (ja_env_l S) a Y

/-- Explicit bidirectional transport of *the very same* recursive matrix witness
for rc_value_s ja_op_s, not just a comparison of purported value objects. -/
theorem jensen_cert_inside {C : M.Domain} (tr : M.TransitiveSet C)
    (ne : Nonempty {x // M.mem x C}) (s a Y W : (rt_model_l C ne).Domain) :
    JensenCert s a Y W ↔ JensenCert s.val a.val Y.val W.val := by
  let φ := rc_value_s ja_op_s
  let env := (((ja_env_l s).push a).push Y).push W
  rw [JensenCert,JensenCert,UnarySchema.denote_iff,UnarySchema.denote_iff]
  have read := rt_model_delta_l tr ne φ.matrix.delta0 env
  have en : image_env_l Subtype.val env =
      (((ja_env_l s.val).push a.val).push Y.val).push W.val := by
    dsimp only [env]
    rw [image_env_push_l (M := rt_model_l C ne) (N := M) (fun v => v.val),
        image_env_push_l (M := rt_model_l C ne) (N := M) (fun v => v.val),
        image_env_push_l (M := rt_model_l C ne) (N := M) (fun v => v.val)]
    rfl
  exact en ▸ read

theorem native_ja_some_cell {U : M.Domain} (ut : M.TransitiveSet U)
    (un : Nonempty {x // M.mem x U}) (s a Y : (rt_model_l U un).Domain)
    (positive : Ja_value_d s a Y)
    (cover : ∀ L : List M.Domain, (∀ y ∈ L, M.mem y U) →
      ∃ C, M.mem C U ∧ M.TransitiveSet C ∧ Rd_closed_d C ∧ ∀ y ∈ L, M.mem y C) :
    ∃ W C, M.mem W U ∧ M.mem C U ∧ M.TransitiveSet C ∧ Rd_closed_d C ∧
      ∃ ss : M.mem s.val C, ∃ aa : M.mem a.val C, ∃ yy : M.mem Y.val C, ∃ ww : M.mem W C,
      JensenCert (M := rt_model_l C ⟨⟨s.val,ss⟩⟩) ⟨_,ss⟩ ⟨_,aa⟩ ⟨_,yy⟩ ⟨W,ww⟩ := by
  obtain ⟨W,cert⟩ := (jensen_exact_witness s a Y).mp positive
  have all : ∀ y ∈ [s.val,a.val,Y.val,W.val], M.mem y U := by
    simp only [List.forall_mem_cons]
    exact ⟨s.property,a.property,Y.property,W.property,by simp⟩
  obtain ⟨C,cu,tc,rc,inc⟩ := cover _ all
  have sc := inc s.val (by simp)
  have ac := inc a.val (by simp)
  have yc := inc Y.val (by simp)
  have wc := inc W.val (by simp)
  exact ⟨W.val,C,W.property,cu,tc,rc,sc,ac,yc,wc,
    (jensen_cert_inside tc ⟨⟨s.val,sc⟩⟩ _ _ _ _).mpr ((jensen_cert_inside ut un s a Y W).mp cert)⟩

#print axioms jensen_exact_witness
#print axioms jensen_cert_inside
#print axioms native_ja_some_cell
end UltimateL.RouteA

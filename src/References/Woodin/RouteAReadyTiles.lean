import RouteANativePositive
import RouteAReadyDefs
namespace UltimateL.RouteA
open YesMetaZFC.SetTheory Definitional.Project InnerModel InnerModel.Relative Descriptive Internal Pmax
open UltimateL.RouteAOriginal.Bounded
variable {M : Structure.{0}}

noncomputable def cert_m {n} (S a Y W : Term n) : Formula 1 n :=
  pred_m (rc_value_s ja_op_s).matrix.toUnarySchema (fun i => [Y,a,S].get i) W

theorem cert_closed {n} (S a Y W : Term n) (hs : S.freeSupport=[]) (ha : a.freeSupport=[])
    (hy : Y.freeSupport=[]) (hw : W.freeSupport=[]) : (cert_m S a Y W).FreeClosed :=
  pred_m_freeClosed _ _ _ (Fin.cases hy (Fin.cases ha (Fin.cases hs (fun i => i.elim0)))) hw

theorem cert_delta {n} (S a Y W : Term n) : (cert_m S a Y W).IsDelta0 :=
  (rc_value_s ja_op_s).matrix.delta0.bind_l _

theorem cert_read {n} (ρ : Env M n) (S a Y W : Term n) :
    Formula.satisfies ρ (cert_m S a Y W) ↔ JensenCert (S.eval ρ) (a.eval ρ) (Y.eval ρ) (W.eval ρ) := by
  rw [cert_m,pred_sat_l,JensenCert,UnarySchema.denote_iff,UnarySchema.denote_iff]
  apply Formula.closed_env_l _ (rc_value_s ja_op_s).matrix.code.closed
  exact funext (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (fun i => i.elim0)))))

noncomputable def ordTile : Formula 1 1 := KP.ord0_m (.bound 0)
theorem ordTileCl : ordTile.FreeClosed := by apply KP.ord0_m_freeClosed; rfl
theorem ordTileD : ordTile.IsDelta0 := KP.ord0_delta_l _
noncomputable def sucTile : Formula 1 (1+1) := KP.succ0_m (.bound 0) (.bound 1)
theorem sucTileCl : sucTile.FreeClosed := by apply KP.succ0_m_freeClosed <;> rfl
theorem sucTileD : sucTile.IsDelta0 := KP.succ0_delta_l ..
noncomputable def jaTile : Formula 1 (2+2) := cert_m (.bound 3) (.bound 2) (.bound 1) (.bound 0)
theorem jaTileCl : jaTile.FreeClosed := by apply cert_closed <;> rfl
theorem jaTileD : jaTile.IsDelta0 := cert_delta ..
noncomputable def coverTile : Formula 1 (2+3) := .conj
  (cert_m (.bound 4) (.bound 2) (.bound 1) (.bound 0))
  (.conj (KP.ord0_m (.bound 2)) (.mem (.bound 3) (.bound 1)))
theorem coverTileCl : coverTile.FreeClosed := by
  exact ⟨cert_closed _ _ _ _ rfl rfl rfl rfl, KP.ord0_m_freeClosed _ rfl, rfl, rfl⟩
theorem coverTileD : coverTile.IsDelta0 := .conj (cert_delta ..) (.conj (KP.ord0_delta_l _) (.mem _ _))

noncomputable def basisTile : Formula 1 (2+5) :=
  ghBasis0_m (.bound 5) (.bound 6) (.bound 4) (.bound 3) (.bound 2) (.bound 1) (.bound 0)
theorem basisTileCl : basisTile.FreeClosed := by apply ghBasis0_m_freeClosed <;> rfl
theorem basisTileD : basisTile.IsDelta0 := ghBasis0_delta ..

-- The source and target can be non-ZF: only their extensionality is used here.
theorem sucTile_read (ex : Extensional M) (ρ : Env M 1) :
    Formula.satisfies ρ (rt_exists_m 1 sucTile) ↔ ∃ y,M.SuccessorOf y (ρ.bound 0) := by
  rw [rt_exists_sat_l]
  exact ⟨fun ⟨v,h⟩ => ⟨v 0,(KP.succ0_sat_l ex _ _ _).mp h⟩,fun ⟨y,h⟩ => ⟨fun _ => y,(KP.succ0_sat_l ex _ _ _).mpr h⟩⟩

theorem jaTile_read (ρ : Env M 2) : Formula.satisfies ρ (rt_exists_m 2 jaTile) ↔
    ∃ Y, Ja_value_d (ρ.bound 1) (ρ.bound 0) Y := by
  rw [rt_exists_sat_l]
  constructor
  · rintro ⟨v,h⟩
    exact ⟨v 1,(jensen_exact_witness ..).mpr ⟨v 0,(cert_read _ _ _ _ _).mp h⟩⟩
  · rintro ⟨Y,h⟩
    obtain ⟨W,yes⟩ := (jensen_exact_witness ..).mp h
    exact ⟨fun i => [W,Y].get i,(cert_read _ _ _ _ _).mpr yes⟩

theorem coverTile_read (ex : Extensional M) (ρ : Env M 2) :
    Formula.satisfies ρ (rt_exists_m 3 coverTile) ↔
      ∃ a Y, KP.Ord0_d a ∧ Ja_value_d (ρ.bound 1) a Y ∧ M.mem (ρ.bound 0) Y := by
  rw [rt_exists_sat_l]
  constructor
  · rintro ⟨v,h⟩
    have h₁ := (Formula.satisfies_conj_iff _ _ _).mp h
    have h₂ := (Formula.satisfies_conj_iff _ _ _).mp h₁.2
    exact ⟨v 2,v 1,(KP.ord0_native_sat_l ex _ _).mp h₂.1,(jensen_exact_witness ..).mpr
       ⟨v 0,(cert_read _ _ _ _ _).mp h₁.1⟩,h₂.2⟩
  · rintro ⟨a,Y,ha,ja,hx⟩
    obtain ⟨W,yes⟩ := (jensen_exact_witness ..).mp ja
    refine ⟨fun i => [W,Y,a].get i,(Formula.satisfies_conj_iff _ _ _).mpr ⟨?_,(Formula.satisfies_conj_iff _ _ _).mpr ⟨?_,?_⟩⟩⟩
    · exact (cert_read _ _ _ _ _).mpr yes
    · exact (KP.ord0_native_sat_l ex _ _).mpr ha
    · exact hx

theorem basisTile_read (ex : Extensional M) (ρ : Env M 2) :
    Formula.satisfies ρ (rt_exists_m 5 basisTile) ↔
    ∃ A B C E d, GhBasis0_d (ρ.bound 0) (ρ.bound 1) A B C E d := by
  rw [rt_exists_sat_l]
  exact ⟨fun ⟨v,h⟩ => ⟨v 4,v 3,v 2,v 1,v 0,(ghBasis0_sat_l ex _ _ _ _ _ _ _ _).mp h⟩,
    fun ⟨A,B,C,E,d,h⟩ => ⟨fun i => [d,E,C,B,A].get i,(ghBasis0_sat_l ex _ _ _ _ _ _ _ _).mpr h⟩⟩

#print axioms cert_read
#print axioms jaTile_read
#print axioms coverTile_read
#print axioms basisTile_read
end UltimateL.RouteA

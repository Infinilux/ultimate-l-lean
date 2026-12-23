import UltimateL_WoodinGHEchoRivals

/-! The countable ordinal is the code of the first actual reply. Each
subsequent code is allowed to move. The second reply must itself admit
every further challenge, with that second reply as the source. -/

namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel Internal Descriptive LargeCardinal FilterZF Ideal Pmax
open UltimateL.Sealing UltimateL.Sealing.Measure
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K

open UltimateL.Sealing.Reduction UltimateL.Intro.Wadge UltimateL.Intro.WeakCollapse
open UltimateL.Intro.Remark44.Bounded InnerModel.Relative Pmax
variable {w R A B C T H X Y D E L P Q S G F a b c d f g h i j k m n p q r s t u v x y z : M.Domain}
variable (hw : M.IsOmega w) (dc : Dc_d J w)
variable (φ : Formula 1 2) (cl : φ.FreeClosed)

def GhMovingMore (w x a B r : M.Domain) : Prop :=
  ∀ b, Kh_counted_d w b → ∃ C s f, Kh_counted_d w C ∧ Kh_counted_d w f ∧
    GhEchoArrow Z false w x a B r b C s f ∧ GhEchoMore Z false w x b C s

def GhMovingSource (w x r : M.Domain) : Prop :=
  ∃ a B, Kh_counted_d w B ∧ GhEchoRoot (M:=M) ghMoveRud true w w w w a w ∧
    GhEchoRoot (M:=M) φ false w x r a B r ∧ GhMovingMore Z w x a B r

/-- On (f,s,C,b,r,B,a,ω,x,c) continue from (s,C,b,ω,x,c). -/
def ghMovingNext (i : Fin 6) : Fin 10 := [1,2,3,7,8,9].get i

noncomputable def ghMovingTail : Formula 1 6 :=
  .forallE (.existsE (.existsE (.existsE
    (.conj (ghEchoStep false) ((ghEchoTail false).rename ghMovingNext)))))

/-- On (B,a,ω,x,r) use the displayed ordinal r, including at the decoder. -/
def ghMovingStart (i : Fin 6) : Fin 5 := [4,0,1,2,3,4].get i
def ghMovingBase (i : Fin 6) : Fin 5 := [2,1,2,2,2,2].get i

noncomputable def ghMovingTest : Formula 1 2 :=
  .existsE (.conj (omega0_m .newest) (.existsE (.existsE
    (.conj ((ghEchoFront ghMoveRud true).rename ghMovingBase)
      (.conj ((ghEchoFront φ false).rename ghMovingStart) (ghMovingTail.rename ghMovingStart))))))

include cl in
theorem gh_moving_test_closed : (ghMovingTest φ).FreeClosed := by
  have step : (ghEchoStep false).FreeClosed :=
    ⟨ghEchoShape_m_freeClosed _ _ _ _ _ _ _ _ _ rfl rfl rfl rfl rfl rfl rfl rfl rfl,
      gh_echo_shift_closed false _ _ _ rfl rfl rfl,ghEchoCheck_m_freeClosed _ _ _ _ rfl rfl rfl rfl⟩
  have tail : ghMovingTail.FreeClosed :=
    ⟨step,(Definitional.Formula.freeClosed_rename ..).mpr step⟩
  exact ⟨omega0_m_freeClosed _ rfl,
    (Definitional.Formula.freeClosed_rename ..).mpr (gh_echo_front_closed _ gh_move_rud_closed true),
    (Definitional.Formula.freeClosed_rename ..).mpr (gh_echo_front_closed φ cl false),
    (Definitional.Formula.freeClosed_rename ..).mpr tail⟩

variable (real : Baire_d J w R) (hc : ∀ z, M.mem z H ↔ Kh_counted_d w z)
variable (ne : Nonempty {z // M.mem z H})
local_alias "N" => rt_model_l H ne

include dc real hc in
set_option maxHeartbeats 3000000 in
theorem gh_moving_tail_read (η : Env N 6) (eq : (η.bound 3).val = w)
    (wb : M.mem w (η.bound 1).val) :
    Formula.satisfies η ghMovingTail ↔
      GhMovingMore Z w (η.bound 4).val (η.bound 2).val (η.bound 1).val (η.bound 0).val := by
  have step (b C s f : N.Domain) :=
    gh_echo_step_read Z dc false real hc ne ((((η.push b).push C).push s).push f) eq wb
  have tail (b C s f : N.Domain) (wc : M.mem w C.val) :=
    gh_echo_tail_read Z dc false real hc ne
      (Env.reindex ((((η.push b).push C).push s).push f) ghMovingNext) eq wc
  simp only [ghMovingTail,Formula.satisfies_forall_iff,Formula.satisfies_exists_iff,
    Formula.satisfies_conj_iff,Formula.satisfies_rename]
  constructor
  · intro ok b bh
    let d : N.Domain := ⟨b,(hc b).mpr bh⟩
    obtain ⟨C,s,f,yes,ext⟩ := ok d
    have adj := (step d C s f).mp yes
    exact ⟨C.val,s.val,f.val,(hc _).mp C.property,(hc _).mp f.property,adj,
      (tail d C s f (adj.1 _ adj.2.1 _ wb)).mp ext⟩
  intro ok b
  obtain ⟨C,s,f,ch,fh,adj,more⟩ := ok b.val ((hc _).mp b.property)
  have sc := (gh_echo_elem_inj Z adj.2.2.2.2.2.1).1.output_mem_of_pairMember adj.2.2.2.2.2.2.1
  let D : N.Domain := ⟨C,(hc _).mpr ch⟩
  let t : N.Domain := ⟨s,(hc _).mpr (gh_hc_trans C ch s sc)⟩
  let g : N.Domain := ⟨f,(hc _).mpr fh⟩
  exact ⟨D,t,g,(step b D t g).mpr adj,(tail b D t g (adj.1 _ adj.2.1 _ wb)).mpr more⟩

#print axioms gh_moving_test_closed
#print axioms gh_moving_tail_read
end UltimateL.Intro.RankMarker

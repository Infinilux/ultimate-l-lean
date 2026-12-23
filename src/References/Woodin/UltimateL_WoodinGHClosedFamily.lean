import UltimateL_WoodinGHAdherent

/-! The numbered presentation space is closed. The two rows for a
coherence check are read together from a single approximation. -/


namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel Internal Descriptive LargeCardinal FilterZF Ideal
open UltimateL.Sealing UltimateL.Sealing.Measure
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K

variable {w N H D β I p W F G t u i j : M.Domain}
    (hw : M.IsOmega w) (idx : Fseq_space_d J w w I)
    (enum : GhEnumeration (M := M) w N)
    (ob : M.IsOrdinal β) (op : M.IsOrdinal p)
    (bij : M.IsSetBijectionFromTo J H D β)
    (ok : ∀ F t, Rd_entry_d F t W → Fn0_d I D F ∧ Fn0_d w p t)

variable {P X : M.Domain} (fam : GhFamily (M := M) w P I D X)

include hw idx enum fam in
theorem gh_family_closed (ff : Fn0_d I D F)
    (approx : ∀ n, M.mem n w → ∃ G, M.mem G X ∧ GhPrefixSlots (M := M) N n F G) :
    M.mem F X := by
  apply (fam F).mpr
  refine ⟨ff,⟨D,ff⟩,?_,?_⟩
  · intro s n U nw sf su
    obtain ⟨l,lw,hit⟩ := gh_slot_of_word hw enum nw sf
    obtain ⟨G,gx,h⟩ := approx l lw
    exact ((fam G).mp gx).2.2.1 s n U nw sf ((hit F G h s U (fun _ a => a)).mp su)
  · intro x xf A read n m U V nu mv nm
    obtain ⟨nw,s,sf,sx,su⟩ := (read n U).mp nu
    obtain ⟨mw,r,rf,rx,rv⟩ := (read m V).mp mv
    obtain ⟨l,lw,hit⟩ := gh_slot_of_word hw enum mw rf
    obtain ⟨G,gx,h⟩ := approx l lw
    obtain ⟨gf,g⟩ := (fam G).mp gx
    obtain ⟨B,_,rd⟩ := gh_normalized_prefix_tower Z hw idx gf xf
    have sr := gh_word_cut Z sf rf (fn0_function_l K xf).1 sx rx nm
    exact g.2.2 x xf B rd n m U V
      ((rd n U).mpr ⟨nw,s,sf,sx,(hit F G h s U sr).mp su⟩)
      ((rd m V).mpr ⟨mw,r,rf,rx,(hit F G h r V (fun _ a => a)).mp rv⟩) nm

variable {q T E A x κ Q B : M.Domain}

set_predicate GhCandidate / ghCandidate_m (w X q T κ Q B p x F t) in M using Z, Z.1 :=
  ⟪F ∈ X ∧ Fn0_d(w,p,t) ∧ ∃ A, rd_entry0_sat_l(F,A,T) ∧ GhLabelRun(w,q,κ,Q,B,A,x,t)⟫

include hw idx enum fam in
set_option maxHeartbeats 1000000 in
theorem gh_candidate_closed {θ : M.Domain} (tr : GhContinuousMap Z w θ I X q T E)
    (xf : Fn0_d w w x) (ff : Fn0_d I D F) (tf : Fn0_d w p t)
    (adherent : GhAdherent (M := M) w W N F t)
    (sound : ∀ G u, Rd_entry_d G u W → GhCandidate (M := M) w X q T κ Q B p x G u) :
    GhCandidate (M := M) w X q T κ Q B p x F t := by
  have fx := gh_family_closed Z hw idx enum fam ff (by
    intro n nw
    obtain ⟨G,u,gu,agree,_⟩ := adherent n nw
    exact ⟨G,(sound G u gu).1,agree⟩)
  obtain ⟨A,fa⟩ := gh_operation_value Z tr fx
  refine ⟨fx,tf,A,fa,?_⟩
  intro n m s r U V a b suc sf sx rf rx su rv na mb active
  have mw := (tf.bound_l mb).1
  obtain ⟨i,iw,hit⟩ := gh_slot_of_word hw enum mw rf
  obtain ⟨j,jw,modulus⟩ := tr.2 N enum i iw
  obtain ⟨l,sl,lw⟩ := hw.1.2 m mw
  obtain ⟨k,kw,jk,lk⟩ := gh_max_nat Z (hw.isOrdinal K) jw lw
  obtain ⟨G,u,gu,agree,ranks⟩ := adherent k kw
  obtain ⟨_,_,A',ga,run⟩ := sound G u gu
  have rows := hit A A' (modulus F A G A' fa ga (gh_slots_down jk agree))
  have mk := lk m sl.predecessor_mem
  have nk := ((hw.isOrdinal K).mem kw).transitive m mk n suc.predecessor_mem
  have sr := gh_word_cut Z sf rf (fn0_function_l K xf).1 sx rx
    (((hw.isOrdinal K).mem mw).transitive.memberSubset suc.predecessor_mem)
  exact run n m s r U V a b suc sf sx rf rx ((rows s U sr).mp su) ((rows r V (fun _ h => h)).mp rv)
    ((ranks n nk a).mp na) ((ranks m mk b).mp mb) active

#print axioms gh_family_closed
#print axioms gh_candidate_closed
end UltimateL.Intro.RankMarker

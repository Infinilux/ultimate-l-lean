import RouteAFairRun
namespace UltimateL.RouteA
open YesMetaZFC.SetTheory Definitional.Project InnerModel InnerModel.Relative Descriptive Internal Pmax
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K
set_predicate AtG / atG_m (R Q i y) in M :=
  ⟪∃ F, rd_entry0_sat_l(i,F,Q) ∧ NamedP(R,F,y)⟫
def Recurrent (w T G : M.Domain) : Prop :=
  ∀ n, M.mem n w → ∃ i, M.mem i w ∧ M.mem n i ∧ Rd_entry_d i G T

/-- Pull an actual internally enumerated task list back through the
fixed first-coordinate function. Every task is then genuinely recurrent. -/
theorem fair_schedule {w f g U L : M.Domain} (hw : M.IsOmega w) (idx : Kc_index_d J w f g)
    (lf : M.IsSetFunctionFromTo J L w U) :
    ∃ T, M.IsSetFunctionFromTo J T w U ∧ (∀ a G, Rd_entry_d a G L → Recurrent w T G) ∧
      ∀ i G, Rd_entry_d i G T → ∃ a, Rd_entry_d i a f ∧ Rd_entry_d a G L := by
  let fn := fn0_of_function_l K lf
  obtain ⟨T,comp⟩ := cp0_exists_l K idx.fst fn
  let tf := fn0_function_l K comp.1
  refine ⟨T,tf,?_,?_⟩
  · intro a G aG n nw
    obtain ⟨i,iw,ni,ia⟩ := fair_times Z hw idx (lf.input_mem_of_pairMember aG) nw
    exact ⟨i,iw,ni,(comp.value_l idx.fst fn ia).mpr aG⟩
  · intro i G iG
    obtain ⟨a,_,ia⟩ := idx.fst.2.1 i (tf.input_mem_of_pairMember iG)
    exact ⟨a,ia,(comp.value_l idx.fst fn ia).mp iG⟩

/-- The set H is constructed by actual separation in N. It is not
assumed rud closed, transitive, elementary, or a member of U. -/
theorem run_hull {w R U Q T D : M.Domain} (hw : M.IsOmega w)
    (qf : M.IsSetFunctionFromTo J Q w U) (tt : M.IsSetFunctionFromTo J T w U)
    (dt : M.IsSetFunctionFromTo J D w U)
    (typed : ∀ i F, Rd_entry_d i F Q → M.IsSetFunctionFromTo J F R U)
    (next : ∀ i j F F' G d, M.SuccessorOf j i → Rd_entry_d i F Q → Rd_entry_d j F' Q →
        Rd_entry_d i G T → Rd_entry_d i d D → Advance R F F' G d) :
    ∃ H, (∀ y, M.mem y H ↔ ∃ i, M.mem i w ∧ AtG R Q i y) ∧
      (∀ p a b, M.mem a H → M.mem b H → KPair_d M p a b → M.mem p H) ∧
      (∀ G, Recurrent w T G → ∀ x r a y, M.mem x H → M.mem r R →
        KPair_d M a x r → Rd_entry_d a y G → M.mem y H) ∧
      ∀ i d, Rd_entry_d i d D → M.mem d H := by
  obtainₛ H,hr := ⟪y ∈ U | ∃ i ∈ w, AtG(R,Q,i,y)⟫
  have hmem y : M.mem y H ↔ ∃ i, M.mem i w ∧ AtG R Q i y := by
    refine (hr y).trans ⟨And.right,fun h => ⟨?_,h⟩⟩
    obtain ⟨i,_,F,iF,r,rr,ry⟩ := h
    exact (typed i F iF).output_mem_of_pairMember ry
  have adj i j y (sj : M.SuccessorOf j i) (iw : M.mem i w) (jw : M.mem j w)
      (h : AtG R Q i y) : AtG R Q j y := by
    obtain ⟨F,iF,fy⟩ := h
    obtain ⟨F',_,jF⟩ := qf.2.2 j jw
    obtain ⟨G,_,iG⟩ := tt.2.2 i iw
    obtain ⟨d,_,id'⟩ := dt.2.2 i iw
    exact ⟨F',jF,(next i j F F' G d sj iF jF iG id').1 y fy⟩
  have persist : ∀ j, M.mem j w → ∀ i, M.mem i j → ∀ y, AtG R Q i y → AtG R Q j y := by
    apply hw.induction (fun j => ∀ i, M.mem i j → ∀ y, AtG R Q i y → AtG R Q j y)
    · obtainₛ S,sr := ⟪j ∈ w | ∀ i ∈ j, ∀ y, AtG(R,Q,i,y) → AtG(R,Q,j,y)⟫
      exact ⟨S,sr⟩
    · intro e he i ie; exact (he i ie).elim
    · intro j jw ih k sj i ik y iy
      obtain ⟨k',sj',kw'⟩ := hw.1.2 j jw
      have kw := (Z.1.eq_of_same_members k' k (fun t => (sj' t).trans (sj t).symm)) ▸ kw'
      rcases (sj i).mp ik with lt|eq
      · exact adj j k y sj jw kw (ih i lt y iy)
      · exact adj j k y sj jw kw (Z.1.eq_of_same_members i j eq ▸ iy)
  refine ⟨H,hmem,?_,?_,?_⟩
  · intro p a b ah bh pp
    obtain ⟨i,iw,ia⟩ := (hmem a).mp ah
    obtain ⟨j,jw,jb⟩ := (hmem b).mp bh
    let ord := hw.isOrdinal K
    have both : ∃ k, M.mem k w ∧ AtG R Q k a ∧ AtG R Q k b := by
      rcases KP.ordinal_trichotomy_l K (ord.mem iw) (ord.mem jw) with rfl|lt|gt
      · exact ⟨i,iw,ia,jb⟩
      · exact ⟨j,jw,persist _ jw _ lt a ia,jb⟩
      · exact ⟨i,iw,ia,persist _ iw _ gt b jb⟩
    obtain ⟨k,kw,⟨F,kF,fa⟩,F',kF',fb⟩ := both
    obtain rfl := qf.1.2 k F F' kF kF'
    obtain ⟨l,sl,lw⟩ := hw.1.2 k kw
    obtain ⟨L,_,lL⟩ := qf.2.2 l lw
    obtain ⟨G,_,kG⟩ := tt.2.2 k kw
    obtain ⟨d,_,kd⟩ := dt.2.2 k kw
    exact (hmem p).mpr ⟨l,lw,L,lL,(next k l F L G d sl kF lL kG kd).2.1 a b p fa fb pp⟩
  · intro G rec x r a y xh rr pa ay
    obtain ⟨n,nw,nx⟩ := (hmem x).mp xh
    obtain ⟨i,iw,ni,iG⟩ := rec _ nw
    obtain ⟨F,iF,fx⟩ := persist i iw n ni x nx
    obtain ⟨j,sj,jw⟩ := hw.1.2 i iw
    obtain ⟨F',_,jF⟩ := qf.2.2 j jw
    obtain ⟨d,_,id'⟩ := dt.2.2 i iw
    exact (hmem y).mpr ⟨j,jw,F',jF,(next i j F F' G d sj iF jF iG id').2.2.1 x r a y fx rr pa ay⟩
  · intro i d id'
    have iw := dt.input_mem_of_pairMember id'
    obtain ⟨j,sj,jw⟩ := hw.1.2 i iw
    obtain ⟨F,_,iF⟩ := qf.2.2 i iw
    obtain ⟨F',_,jF⟩ := qf.2.2 j jw
    obtain ⟨G,_,iG⟩ := tt.2.2 i iw
    exact (hmem d).mpr ⟨j,jw,F',jF,(next i j F F' G d sj iF jF iG id').2.2.2⟩

#print axioms fair_schedule
#print axioms run_hull
end UltimateL.RouteA

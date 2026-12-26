import UltimateL_WoodinGHNormPassingDescent
import UltimateL_WoodinGHNormHighIndex
import UltimateL_WoodinGHNormPowerStability

/-! Repeating the proper descent requires precisely completeness of the
named real-powerset *already in the passing microstep*. We never move
the read to a later microstep in order to insert a missing parameter. -/
namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel InnerModel.Relative Internal Descriptive LargeCardinal Pmax
open UltimateL.Sealing UltimateL.Sealing.Measure UltimateL.Sealing.Reduction
open UltimateL.Intro.Wadge UltimateL.Intro.WeakCollapse UltimateL.Intro.Remark44.Bounded
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K
local_alias "K₁" => ZF.models_kpi_l Z
set_option maxHeartbeats 2100000
attribute [local irreducible] ghNormExternalEval ghNormActualWindowRead
local_alias "ev" => ghNormExternalEval ghNormActualWindowRead

theorem GhNormPassingMicro.descend_high {b : Basis M} {R x f g H B P S β U t : M.Domain}
    (bs : b.Valid Z R) (idx : Kc_index_d J b.w f g)
    (sel : GhNormCanonicalFrame Z (b:=b) R (GhNormActualRaw Z ev b.w R b.T x f g) H B P S β U t)
    {γ V W i T C q L r E : M.Domain}
    (m : GhNormPassingMicro Z b.w R S γ V W i T C q L r E) (rr : M.mem r R) (high : GhNormHighIndex (M:=M) γ)
    (power : ∀y,M.mem y C ↔ M.mem y W ∧ M.MemberSubset y R) :
    ∃ γ' V' W' T' C' q' L', M.mem γ' γ ∧ GhNormHighIndex (M:=M) γ' ∧
       GhNormPassingMicro Z b.w R S γ' V' W' i T' C' q' L' r E ∧
       ∀ s z, M.mem s R → M.mem z R →
        ((∃ Y,Rd_entry_d s Y L ∧ M.mem z Y) ↔ ∃ Y,Rd_entry_d s Y L' ∧ M.mem z Y) := by
  let seed := sel.genuine.seed
  have ss := sel.genuine.seed.transitive
  have rs : M.mem R S := by
    obtain ⟨p,pair,tc⟩ := seed
    exact tc.1 p tc.2.1 R ((pair R).mpr (.inr rfl))
  have tv := ja_transitive_l S K₁ ss m.predecessor.2
  obtain ⟨δ,sd⟩ := KP.exists_successor K γ
  have od := KP.successor_isOrdinal K m.predecessor.1 sd
  obtain ⟨W₀,JW⟩ := ja_value_exists_l S K₁ δ
  have eq := jh_step_unique_l K₁ (ja_successor_l S K₁ m.predecessor.1 sd m.predecessor.2 JW) m.successor
  have JW' := eq ▸ JW
  have au := ja_ordinal_subset_l K₁ ss od JW' γ sd.predecessor_mem
  obtain ⟨e,empty⟩ := KP.exists_empty K
  obtain ⟨S₀,js⟩ := ja_value_exists_l S K₁ e
  rw [ja_zero_l S K₁ empty js] at js
  have su := ja_mem_l S K₁ (od.empty_mem_of_nonempty K ⟨γ,sd.predecessor_mem⟩ empty) js JW'
  obtain ⟨FS,fsw,fs⟩ := gh_norm_successor_signed_seed_names Z bs.reals idx bs.finite sel.genuine.generatorSubset
      sel.genuine.downset seed tv m.successor su
  obtain ⟨B₀,P₀,Q₀,tower,it⟩ := m.micro
  obtain ⟨tw,tr⟩ := tower.inside i T it
  have trw := ja_transitive_l S K₁ ss JW'
  have cw := trw T tw C m.power_in
  have nz : ∃j,M.mem j γ := by
    apply Classical.byContradiction
    intro no
    have old := ja_zero_l S K₁ (fun j h=>no ⟨j,h⟩) m.predecessor.2
    exact gh_norm_successor_no_full_powerset Z bs.reals idx tv m.successor
     (ja_seed_l S K₁ JW' R rs) fsw (old.symm ▸ fs) cw power
  have keep : M.mem q T ∧ M.mem L T := by
    obtain ⟨_,_,_,_,_,_,_,_,_,lt,_,_,_,_,_,p,_,_,_,_,_,_⟩ := m.positive
    exact ⟨p.2.2.1,lt⟩
  let Φ := ghNormRowQueries ++ (ghNormPowerQueries++(ghNormTraceQueries++ghNormHighQueries))
  obtain ⟨A,H₀,G,D,F,γ',V',W',T',d⟩ := gh_norm_native_micro_descent Z bs.reals idx ss m.predecessor m.successor
    nz rs su au fsw fs cw power tower it m.power_in [q,L]
    (by simp only [List.forall_mem_cons];exact ⟨trw T tw q keep.1,trw T tw L keep.2,by simp⟩) Φ
  obtain ⟨q',_,qq⟩ := d.collapse.copy.function.2.1 q (d.fragment.keep q (by simp))
  obtain ⟨L',_,ll⟩ := d.collapse.copy.function.2.1 L (d.fragment.keep L (by simp))
  have tape := d.move_root Z bs.reals.1 (fun v h=>List.mem_append_right _ (List.mem_append_right _ (List.mem_append_left _ h))) qq ll m.positive
  obtain ⟨_,_,_,twr,ip⟩ := d.micro
  have tr' := (twr.inside i T' ip).2
  obtain ⟨fn',oq',rows⟩ := gh_norm_copied_row Z d.fragment d.transitive d.collapse (fun _ h=>List.mem_append_left _ h)
    ss rs tr tr' keep.2 m.function m.ordinal d.micro_image ll qq
  obtain ⟨C',_,ct,_,exactC,pV⟩ := gh_norm_compressed_power Z d
    (fun v h=>List.mem_append_right _ (List.mem_append_left _ h)) ss rs trw m.power_in power
    (fun y h=>((m.power_base y).mp h).1)
  have pT (y : M.Domain) : M.mem y C' ↔ M.mem y T' ∧ M.MemberSubset y R :=
    ⟨fun h=>⟨tr' C' ct y h,((exactC y).mp h).2⟩,fun h=>(exactC y).mpr
      ⟨d.collapse.transit T' (d.collapse.copy.function.bound_l d.micro_image).2 y h.1,h.2⟩⟩
  have hi := d.high_index Z (fun _ h=>List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ h))) high
  exact ⟨γ',V',W',T',C',q',L',d.strictly_earlier,hi,
   ⟨d.stage,d.successor,d.micro,ct,pV,pT,oq',fn',tape,fun z zr=>(m.row z zr).trans (rows r z rr zr)⟩,rows⟩

theorem gh_norm_high_passing_start {b : Basis M} {R x f g H B P S β U t : M.Domain}
    (bs : b.Valid Z R) (dc : Dc_d J b.w) (idx : Kc_index_d J b.w f g) (xr : M.mem x R)
    (sel : GhNormCanonicalFrame Z (b:=b) R (GhNormActualRaw Z ev b.w R b.T x f g) H B P S β U t) :
    ∃ r E γ V δ W i T P' q L,
      M.mem r R ∧ M.MemberSubset E R ∧ GhFixedGoal (M:=M) x f g E R ∧
      (∀Y,M.MemberSubset Y R → GhFixedGoal (M:=M) x f g Y R → GhSignedReducible Z R b.T E Y) ∧
      M.SuccessorOf δ γ ∧ M.mem δ β ∧ Ja_d S δ W ∧ GhNormHighIndex (M:=M) γ ∧
      GhNormPassingMicro Z b.w R S γ V W i T P' q L r E := by
  obtain ⟨_,_,i,_,_,_,r,E,_,_,_,_,_,γ,V,W,T,L,q,δ,P',base,next,m,_,old,ll,qq,_,oq,_,fn,succ,db,stage,rr,er,goal,
      least,_,read,_,_,_,_,pt,_,_,pT,pV,_⟩ := gh_norm_earlier_power_row Z bs dc idx xr sel (ghNormTraceQueries++ghNormHighQueries)
  have tape := m.move_root Z bs.reals.1 (fun _ h=>List.mem_append_right _ (List.mem_append_right _ (List.mem_append_left _ h))) qq ll old
  have hi := m.high_index Z (fun _ h=>List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ h)))
        (gh_norm_selected_high_index Z bs dc idx xr sel base next)
  exact ⟨r,E,γ,V,δ,W,i,T,P',q,L,rr,er,goal,least,succ,db,stage,hi,
    ⟨m.stage,m.successor,m.micro,pt,pV,pT,oq,fn,tape,read⟩⟩

#print axioms GhNormPassingMicro.descend_high
#print axioms gh_norm_high_passing_start
end UltimateL.Intro.RankMarker

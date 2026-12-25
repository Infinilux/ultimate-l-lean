import UltimateL_WoodinSTFixedInstance

/-! For the final contradiction, the fixed OD decoder is needed only to
start the test. A successful replacement may use a different closed decoder,
as long as it still passes the actual marked graph test at the same reals.
This is a reduction of the proof obligation, not a witness existence proof. -/

namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel InnerModel.Relative Internal Descriptive LargeCardinal FilterZF Pmax
open UltimateL.Intro UltimateL.Sealing UltimateL.Sealing.Reduction UltimateL.Intro.Wadge
open UltimateL.Intro.Remark44.Bounded UltimateL.Intro.WeakCollapse

/-- Only the original traced context and ordinal-definable real arguments
are required. The replacement decoder is closed and has the original arity. -/
def GhSTFlexibleDecoder : Prop :=
  GhTraced fun {L} B R => ∀ w x f g θ,
    Baire_d (kp_pair_l (ZF.modelsKP B)) w R → Theta (kp_pair_l (ZF.modelsKP B)) R θ →
    L.mem x R → Kc_index_d (kp_pair_l (ZF.modelsKP B)) w f g →
    Od_d (M := L) x → Od_d (M := L) f → Od_d (M := L) g →
    (∃ E, L.MemberSubset E R ∧ GhFixedGoal (M := L) x f g E R) →
    ∃ (φ : Formula 1 2) (cl : φ.FreeClosed), ∃ E,
      Rt_truth_d E R (ghTraceReal φ cl) (fun j => [x,f,g].get j) ∧ GhPresented B w R θ E

theorem gh_separation_of_flexible_decoder (find : GhSTFlexibleDecoder) :
    Derives ultimateZFC (negative traceSentence) := by
  apply gh_separation_of_no_unpresented_tests
  rintro ⟨V,C,cnt,tr,u,w,R,Γ,A,S,real,top,ag,t,d,k,_,_,_,v,r,P,low,read,_,ne,up,θ,th,all⟩
  let D := ZFC.models_zf_l C
  let Z := la_model_zf_l S D t.transitive
  let L := relativeModel D S
  let U := t.real D
  let HZ := ZFC.models_zf_l (hod_zfc Z)
  obtain ⟨sub,ub⟩ := (top A).mp ag
  obtain ⟨x,xp⟩ := ne
  obtain ⟨f,g,idx⟩ := kc_index_exists_l (ZFC.models_zf_l k) low.1
  have lower := cut_baire_up HZ d (ZFC.models_zf_l k) low
  let i := ghHodIncl Z
  let inc : FullMap (d.model HZ) (hod_model_l Z) := ⟨Subtype.val,fun _ _ h => Subtype.ext h,
    rank_inclusion (v_transitive_l _ d.rank) d.ne⟩
  have mid := idx.image_l (ZFC.models_zf_l k) HZ inc.map inc.inj inc.full low.1
  have high := mid.image_l HZ Z i.map i.inj i.full lower.1
  have xr : L.mem x.val.val U := real_image Z i.inj i.full HZ lower up (x:=x.val) ((read x).mp xp).1
  obtain ⟨start,miss⟩ := all x xp f g idx
  obtain ⟨φ,cl,E,pass,presented⟩ :=
    find V C cnt u.woodins tr real sub ub t _ _ _ _ _ up th xr high
      (hod_od_l x.val.property) (hod_od_l f.val.property) (hod_od_l g.val.property) start
  exact miss φ cl E pass presented

#print axioms gh_separation_of_flexible_decoder
end UltimateL.Intro.RankMarker

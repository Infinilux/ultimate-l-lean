import RouteAFiniteCell
import YesMetaZFC.SetTheory.InnerModel.Separation.Family

namespace UltimateL.RouteA
open YesMetaZFC.SetTheory Definitional.Project InnerModel Internal
variable {M : Structure.{0}} (K : M.Models KP)
local_alias "J" => kp_pair_l K
/-- Read any named functional graph on a named input, in an ambient
rudimentarily closed H, *without* assuming that H is transitive. -/
theorem hull_lookup {H G a y : M.Domain} (hr : Rd_closed_d H)
    (gh : M.mem G H) (ah : M.mem a H) (funG : M.IsSetFunction J G) (ay : Rd_entry_d a y G) :
    M.mem y H := by
  obtain ⟨A,aH,sing⟩ := hr.exists_l K .pair ah ah ah
  obtain ⟨B,bH,ran⟩ := hr.exists_l K .range gh gh gh
  obtain ⟨C,cH,prod⟩ := hr.exists_l K .prod aH bH aH
  obtain ⟨D,dH,diff⟩ := hr.exists_l K .diff gh cH gh
  obtain ⟨P,pH,sub⟩ := hr.exists_l K .diff gh dH gh
  have law t : M.mem t P ↔ M.mem t G ∧ M.mem t C := by
    refine (sub t).trans ?_
    exact ⟨fun ⟨h,k⟩ => ⟨h,Classical.byContradiction fun nh => k ((diff t).mpr ⟨h,nh⟩)⟩,
      fun ⟨h,k⟩ => ⟨h,fun td => ((diff t).mp td).2 k⟩⟩
  obtain ⟨Y,yH,rP⟩ := hr.exists_l K .range pH pH pH
  have single v : M.mem v Y ↔ v = y := by
    constructor
    · intro vy
      obtain ⟨b,p,bp,pp⟩ := (rP v).mp vy
      obtain ⟨b',v',ba,_,pair⟩ := (prod p).mp ((law p).mp pp).2
      obtain ⟨rfl,rfl⟩ := kpair_injective_l M bp pair
      have ba' := ((sing b).mp ba).elim id id
      subst b
      exact funG.2 a v y ⟨p,bp,((law p).mp pp).1⟩ ay
    · rintro rfl
      obtain ⟨p,pp,pg⟩ := ay
      exact (rP v).mpr ⟨a,p,pp,(law p).mpr ⟨pg,(prod p).mpr
        ⟨a,v,(sing a).mpr (.inl rfl),(ran v).mpr ⟨a,p,pp,pg⟩,pp⟩⟩⟩
  obtain ⟨z,zH,un⟩ := hr.exists_l K .union yH yH yH
  have zy : z = y := K.1.eq_of_same_members _ _ (fun t => (un t).trans
    ⟨fun ⟨v,vY,tv⟩ => (single v).mp vY ▸ tv,fun ty => ⟨y,(single y).mpr rfl,ty⟩⟩)
  exact zy ▸ zH

variable {H C W R : M.Domain} (wn : Nonempty {v // M.mem v W}) (cn : Nonempty {v // M.mem v C})
variable (inter : ∀ y, M.mem y W ↔ M.mem y H ∧ M.mem y C)
def cellInc : (rt_model_l W wn).Domain → (rt_model_l C cn).Domain :=
  fun x => ⟨x.val,((inter x.val).mp x.property).2⟩

/-- The exact substantive field of GHLocalSkolemFamily.GhSkolemResponds,
copied without additional witness-selection strength. -/
def Responds {n} (q : UnarySchema n) (G : M.Domain) : Prop :=
  ∀ (ρ : Env (rt_model_l C cn) n) (v : Fin (n+1) → (rt_model_l C cn).Domain) t,
    M.mem t C → (∀ i, v i.castSucc = ρ.bound i) →
    Rt_tuple_d (fun i => (v i).val) t → (∃ y, q.denote ρ y) →
    ∃ (r a : M.Domain) (y : (rt_model_l C cn).Domain), M.mem r R ∧ KPair_d M a t r ∧
      Rd_entry_d a y.val G ∧ q.denote ρ y

/-- Every source query with its genuine response graph named as a single
object has a witness in H∩C. Arbitrarily high or unnamed objects of C need
not be in H.  All real attempts at the prescribed tape are retained. -/
theorem named_response {n} {q : UnarySchema n} {G : M.Domain} (rudH : Rd_closed_d H)
    (rudC : Rd_closed_d C) (reals : M.MemberSubset R H) (gH : M.mem G H)
    (funG : M.IsSetFunction J G) (resp : Responds (R := R) cn q G)
    (ρ : Env (rt_model_l W wn) n)
    (yes : ∃ y, q.denote (image_env_l (cellInc wn cn inter) ρ) y) :
    ∃ y : (rt_model_l W wn).Domain, q.denote (image_env_l (cellInc wn cn inter) ρ)
      (cellInc wn cn inter y) := by
  obtain ⟨dummy⟩ := wn
  let e := cellInc ⟨dummy⟩ cn inter
  let η := image_env_l e ρ
  let v : Fin (n+1) → (rt_model_l C cn).Domain := Fin.lastCases (e dummy) η.bound
  have args j : v j.castSucc = η.bound j := Fin.lastCases_castSucc ..
  have vh : ∀ j, M.mem (v j).val H := by
    apply Fin.lastCases
    · rw [show v (Fin.last n) = e dummy from Fin.lastCases_last ..]
      exact ((inter _).mp dummy.property).1
    · intro k; rw [args k]; exact ((inter _).mp (ρ.bound k).property).1
  obtain ⟨t,th,tp⟩ := InnerModel.rt_tuple_closed_l K rudH (fun i => (v i).val) vh
  obtain ⟨t',tc,tp'⟩ := InnerModel.rt_tuple_closed_l K rudC (fun i => (v i).val) (fun i => (v i).property)
  have teq : t = t' := rt_tuple_unique_l K.1 tp tp'
  obtain ⟨r,a,y,rr,pair,out,truth⟩ := resp η v t (teq ▸ tc) args tp yes
  have ah := rudH .opair t r t th (reals r rr) th a (rd_opair_value_l K.1 pair)
  have yh := hull_lookup K rudH gH ah funG out
  exact ⟨⟨y.val,(inter _).mpr ⟨yh,y.property⟩⟩,truth⟩

#print axioms hull_lookup
#print axioms named_response
end UltimateL.RouteA

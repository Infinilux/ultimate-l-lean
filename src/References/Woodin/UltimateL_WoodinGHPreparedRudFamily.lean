import UltimateL_WoodinGHMenuFamilies
/-! Take arbitrary old-name triples, recognized by one fixed tag on
the prepared chart. The extra fiber names may be output members, but
never masquerade as parameters of the original thirteen operations. -/
namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel InnerModel.Relative Internal Descriptive LargeCardinal FilterZF Pmax
open UltimateL.Sealing UltimateL.Sealing.Measure UltimateL.Sealing.Reduction
open UltimateL.Intro.Remark44.Bounded UltimateL.Intro.WeakCollapse
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K
variable {w R θ f g e h T U H F P Q : M.Domain} (real : Baire_d J w R)
 (ad : AD_d J) (dc : Dc_d J w) (th : Theta J R θ) (idx : Kc_index_d J w f g)

include real ad dc th idx in
set_option maxHeartbeats 2500000 in
theorem gh_prepared_rud_family
    (et : ∀ t, ¬ M.mem t e) (hr : M.mem h R)
    (old : Wc_map_d R P T F) (new' : Wc_map_d R Q U H)
    (ed : ∀ a b z y, Rd_entry_d a z H → Rd_entry_d b y H → (Rd_entry_d a b Q ↔ M.mem z y))
    (ep : GhBinaryTest Z w R θ (fun a b => Rd_entry_d a b Q))
    (lift : ∀ p a z, M.mem p R → GhCodePair w f g p h a → Rd_entry_d p z F → Rd_entry_d a z H)
    (k : Rd_sym) (sup : ∀ t, GhRudOutcome (M:=M) T k t → M.MemberSubset t U) :
    GhRudFamily Z w R θ U H (fun t => t=e ∨ GhRudOutcome (M:=M) T k t) := by
  classical
  let D a := if ar : M.mem a R then (new'.function.2.1 a ar).choose else T
  have rdD a (ar : M.mem a R) : Rd_entry_d a (D a) H := by
    simpa [ar,D] using (new'.function.2.1 a ar).choose_spec.2
  let ok (a : M.Domain) := ∃ p, M.mem p R ∧ GhCodePair w f g p h a
  obtain ⟨l,r,co⟩ := gh_coordinates Z real
  have rf a (ar : M.mem a R) := fn0_of_function_l K ((real.2 a).mp ar)
  have fr {a} (af : Fn0_d w w a) := (real.2 a).mpr (fn0_function_l K af)
  have tagok (a : M.Domain → M.Domain) (an : GhRealName (M:=M) w a) :
      GhPointclass Z w R θ (fun x => ok (a x)) :=
    gh_pc_ex Z real ad dc th co (body:=fun x p => GhCodePair w f g p h (a x))
      (gh_pc_name_tag Z real ad dc th co (gh_pc_unconditional_top Z real ad dc th) co.2.1 (gh_real_comp Z real an co.1) f g h hr)
  have olda a (ao : ok a) : M.mem (D a) T := by
    obtain ⟨p,pr,pa⟩ := ao
    obtain ⟨x,xt,px⟩ := old.function.2.1 p pr
    exact ((fn0_function_l K new'.function).1.2 a _ x (rdD a (fr pa.1)) (lift p a x pr pa px)).symm ▸ xt
  have oldo x (xt : M.mem x T) : ∃ a, M.mem a R ∧ ok a ∧ D a=x := by
    obtain ⟨p,pr,px⟩ := old.onto x xt
    obtain ⟨a,pa⟩ := gh_codePair_exists Z real.1 idx (rf p pr) (rf h hr)
    exact ⟨a,fr pa.1,⟨p,pr,pa⟩,(fn0_function_l K new'.function).1.2 _ _ _ (rdD a (fr pa.1)) (lift p a x pr pa px)⟩
  let a (j : M.Domain) := l j
  let b (j : M.Domain) := l (r j)
  let c (j : M.Domain) := r (r j)
  have tuple x y z (xr : M.mem x R) (yr : M.mem y R) (zr : M.mem z R) :
      ∃ j, M.mem j R ∧ a j=x ∧ b j=y ∧ c j=z := by
    obtain ⟨t,tf,ty,tz⟩ := co.2.2 y z (rf y yr) (rf z zr)
    obtain ⟨j,jf,jx,jt⟩ := co.2.2 x t (rf x xr) tf
    exact ⟨j,fr jf,jx,(by simp [b,jt,ty]),(by simp [c,jt,tz])⟩
  let valid j := ok (a j) ∧ ok (b j) ∧ ok (c j)
  let value j := (rd_fun_exists_l K k (D (a j)) (D (b j)) (D (c j))).choose
  have act j : Rd_fun_d k (D (a j)) (D (b j)) (D (c j)) (value j) := (rd_fun_exists_l K ..).choose_spec
  let u j := if valid j then value j else e
  let test j p := valid j ∧ Rd_mem_d k (D (a j)) (D (b j)) (D (c j)) (D p)
  have good j (v : valid j) : GhRudOutcome (M:=M) T k (value j) :=
    ⟨_,_,_,olda _ v.1,olda _ v.2.1,olda _ v.2.2,act j⟩
  have pc : GhBinaryTest Z w R θ test := by
    intro A B an bn
    have la := gh_real_comp Z real co.1 an
    have ra := gh_real_comp Z real co.2.1 an
    have ba := gh_real_comp Z real co.1 ra
    have ca := gh_real_comp Z real co.2.1 ra
    exact gh_pc_and Z real ad dc th (gh_pc_and Z real ad dc th (tagok _ la)
      (gh_pc_and Z real ad dc th (tagok _ ba) (tagok _ ca)))
      (gh_four_named_rud_test Z real ad dc th new' ed @ep D rdD k _ (gh_four_names la ba ca bn))
  have inv : ∃ j, M.mem j R ∧ ¬ valid j := by
    obtain ⟨t,tr,ne⟩ : ∃ t, M.mem t R ∧ t≠h := by
      by_cases fh : f=h
      · exact ⟨g,fr idx.snd,fh ▸ Ne.symm (gh_index_distinct Z real.1 idx)⟩
      · exact ⟨f,fr idx.fst,fh⟩
    obtain ⟨v,cc⟩ := gh_codePair_exists Z real.1 idx idx.fst (rf t tr)
    obtain ⟨j,jr,ja,_,_⟩ := tuple v v v (fr cc.1) (fr cc.1) (fr cc.1)
    refine ⟨j,jr,?_⟩
    intro yes
    obtain ⟨p,pr,pp⟩ := yes.1
    rw [ja] at pp
    exact ne (gh_codePair_inj Z idx idx.fst (rf t tr) (rf p pr) (rf h hr) cc pp).2
  refine ⟨u,test,?_,@pc,?_,?_⟩
  · intro j _; by_cases v : valid j
    · simpa [u,v] using sup (value j) (good j v)
    · simpa [u,v] using (show M.MemberSubset e U from fun z ze => (et z ze).elim)
  · intro j b' y _ by'
    obtain rfl := (fn0_function_l K new'.function).1.2 _ _ _ by' (rdD _ (new'.function.bound_l by').1)
    by_cases v : valid j
    · simpa [test,u,v] using (act j (D b')).symm
    · simp [test,u,v,et]
  · intro t
    constructor
    · rintro (rfl|⟨x,y,z,xt,yt,zt,v⟩)
      · obtain ⟨j,jr,n⟩ := inv
        exact ⟨j,jr,by simp [u,n]⟩
      · obtain ⟨p,pr,po,px⟩ := oldo x xt
        obtain ⟨q,qr,qo,qy⟩ := oldo y yt
        obtain ⟨s,sr,so,sz⟩ := oldo z zt
        obtain ⟨j,jr,ja,jb,jc⟩ := tuple p q s pr qr sr
        have val : valid j := ⟨ja ▸ po,jb ▸ qo,jc ▸ so⟩
        have rj := act j
        rw [ja,jb,jc,px,qy,sz] at rj
        exact ⟨j,jr,by simpa [u,val] using rd_fun_unique_l Z.1 v rj⟩
    · rintro ⟨j,_,rfl⟩
      by_cases v : valid j
      · exact .inr (by simpa [u,v] using good j v)
      · exact .inl (by simp [u,v])
#print axioms gh_prepared_rud_family
end UltimateL.Intro.RankMarker

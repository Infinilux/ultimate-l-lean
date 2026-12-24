import UltimateL_WoodinGHNormPackedOracle
namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel InnerModel.Relative Internal Descriptive LargeCardinal Pmax
open UltimateL.Intro.Remark44.Bounded UltimateL.Intro.WeakCollapse
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K

private noncomputable def pairAt {n : Nat} (a b f g c : Fin n) : Rt_form_m n :=
  kc_rt_rename_m ghTablePair (fun i => [a,b,f,g,c].get i)
private noncomputable def edgeAt {n : Nat} (a b f g : Fin n) : Rt_form_m n :=
  kc_rt_rename_m gh_real_edge_t (fun i => [a,b,f,g].get i)

private theorem pairAt_read {n : Nat} {w R H : M.Domain} (s : Fin n → M.Domain)
    (a b f g c : Fin n) (real : Baire_d J w R) (idx : Kc_index_d J w (s f) (s g))
    (h : ∀ i, M.mem (s i) R) :
    Rt_truth_d H R (pairAt a b f g c) s ↔ GhCodePair w (s f) (s g) (s a) (s b) (s c) := by
  let t : Fin 5 → Fin n := fun i => [a,b,f,g,c].get i
  have eq : s ∘ t = fun i => [s a,s b,s f,s g,s c].get i :=
    funext (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (fun i=>i.elim0))))))
  exact (kc_rt_rename_truth_l ghTablePair t H R s).trans
    ((Iff.of_eq (congrArg (Rt_truth_d H R ghTablePair) eq)).trans (gh_table_pair Z real idx (h a) (h b) (h c)))

private theorem edgeAt_read {n : Nat} {R H : M.Domain} (s : Fin n → M.Domain) (a b f g : Fin n) :
    Rt_truth_d H R (edgeAt a b f g) s ↔ Rt_truth_d H R gh_real_edge_t
      (fun i => [s a,s b,s f,s g].get i) := by
  let t : Fin 4 → Fin n := fun i => [a,b,f,g].get i
  have eq : s ∘ t = fun i => [s a,s b,s f,s g].get i :=
    funext (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (fun i=>i.elim0)))))
  exact (kc_rt_rename_truth_l gh_real_edge_t t H R s).trans
    (Iff.of_eq (congrArg (Rt_truth_d H R gh_real_edge_t) eq))

private noncomputable def readLane : Rt_form_m 3 := edgeAt 0 1 1 2

private noncomputable def evalBody (raw : Rt_form_m 6) : Rt_form_m 11 :=
  .conj (pairAt 6 5 9 10 7) (.conj (pairAt 5 9 9 10 3)
    (.conj (pairAt 6 9 9 10 4) (.conj (pairAt 2 1 9 10 0) (.conj (edgeAt 0 10 9 10)
      (gh_rt_decode_m readLane raw (fun i => [3,4,2,1,9,10].get i) (fun i => [9,10].get i))))))

/-- Compile the six named real arguments of a reflected stage test to a
single external query c=(r,z), keeping the two mutable object names b,D
inside H. Only c,x,f,g are free, not H's choice of names. -/
noncomputable def ghNormExternalEval (raw : Rt_form_m 6) : Rt_form_m 4 :=
  .existsR (.existsR (.existsR (.existsR (.existsR (.existsR (.existsR (evalBody raw)))))))

private theorem evalBody_read {w R f g H K₀ tag : M.Domain}
    (real : Baire_d J w R) (idx : Kc_index_d J w f g)
    (raw : Rt_form_m 6)
    (data : ∀ u, M.mem u R → (M.mem u K₀ ↔ Rt_truth_d H R gh_real_edge_t (fun i => [u,f,f,g].get i)))
    (md : ∀ u, M.mem u R → (u=tag ↔ Rt_truth_d H R gh_real_edge_t (fun i => [u,g,f,g].get i)))
    (s : Fin 11 → M.Domain) (hv : ∀ i, M.mem (s i) R) (hf : s 9 = f) (hg : s 10 = g) :
    Rt_truth_d H R (evalBody raw) s ↔
      GhCodePair w f g (s 6) (s 5) (s 7) ∧ GhCodePair w f g (s 5) f (s 3) ∧
      GhCodePair w f g (s 6) f (s 4) ∧ GhCodePair w f g (s 2) (s 1) (s 0) ∧
      s 0=tag ∧ Rt_truth_d K₀ R raw (fun i => [s 3,s 4,s 2,s 1,f,g].get i) := by
  subst f; subst g
  let a : Fin 6 → Fin 11 := fun i => [3,4,2,1,9,10].get i
  let p : Fin 2 → Fin 11 := fun i => [9,10].get i
  have fixed u : (fun i : Fin 4 => [(Fin.cases u (s ∘ p) : Fin 3 → M.Domain) 0,(Fin.cases u (s ∘ p) : Fin 3 → M.Domain) 1,
      (Fin.cases u (s ∘ p) : Fin 3 → M.Domain) 1,(Fin.cases u (s ∘ p) : Fin 3 → M.Domain) 2].get i) = (fun i => [u,s 9,s 9,s 10].get i) :=
    funext (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (fun j=>j.elim0)))))
  have rd u (ur : M.mem u R) : M.mem u K₀ ↔ Rt_truth_d H R readLane (Fin.cases u (s ∘ p)) := by
    refine (data u ur).trans ?_
    exact ((edgeAt_read (H:=H) (R:=R) (Fin.cases u (s ∘ p) : Fin 3 → M.Domain) 0 1 1 2).trans
      (Iff.of_eq (congrArg (Rt_truth_d H R gh_real_edge_t) (fixed u)))).symm
  have eq : s ∘ a = (fun i=>[s 3,s 4,s 2,s 1,s 9,s 10].get i) :=
    funext (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl
      (Fin.cases rfl (fun j=>j.elim0)))))))
  have last := (gh_rt_decode_truth readLane raw a p s rd (fun i => hv _)).trans
    (Iff.of_eq (congrArg (Rt_truth_d K₀ R raw) eq))
  exact and_congr (pairAt_read Z s _ _ _ _ _ real idx hv) (and_congr
    (pairAt_read Z s _ _ _ _ _ real idx hv) (and_congr (pairAt_read Z s _ _ _ _ _ real idx hv)
      (and_congr (pairAt_read Z s _ _ _ _ _ real idx hv)
        (and_congr ((edgeAt_read s _ _ _ _).trans (md _ (hv 0)).symm) last))))


set_option maxHeartbeats 1800000 in
/-- True row values survive both graph tagging and arbitrary choices of names
for the two marked objects. In particular changing the witness-name tuple
does not change the externally visible label (r,z). -/
theorem gh_norm_external_eval_on_pair {w R f g H K₀ label x r z c az ar b d : M.Domain}
    (real : Baire_d J w R) (idx : Kc_index_d J w f g) (raw : Rt_form_m 6)
    (data : ∀ u, M.mem u R → (M.mem u K₀ ↔ Rt_truth_d H R gh_real_edge_t (fun i => [u,f,f,g].get i)))
    (md : ∀ u, M.mem u R → (u=label ↔ Rt_truth_d H R gh_real_edge_t (fun i => [u,g,f,g].get i)))
    (xr : M.mem x R) (rr : M.mem r R) (zr : M.mem z R) (br : M.mem b R) (dr : M.mem d R)
    (p₀ : GhCodePair w f g r z c) (p₁ : GhCodePair w f g z f az)
    (p₂ : GhCodePair w f g r f ar) (p₃ : GhCodePair w f g b d label) :
    Rt_truth_d H R (ghNormExternalEval raw) (fun i=>[c,x,f,g].get i) ↔
      Rt_truth_d K₀ R raw (fun i=>[az,ar,b,d,f,g].get i) := by
  let v : Fin 4 → M.Domain := fun i => [c,x,f,g].get i
  let σ r₀ z₀ ar₀ az₀ b₀ d₀ label₀ : Fin 11 → M.Domain := Fin.cases label₀
    (Fin.cases d₀ (Fin.cases b₀ (Fin.cases az₀ (Fin.cases ar₀ (Fin.cases z₀ (Fin.cases r₀ v))))))
  have cr := (real.2 c).mpr (fn0_function_l K p₀.1)
  have fr := (real.2 f).mpr (fn0_function_l K idx.fst)
  have gr := (real.2 g).mpr (fn0_function_l K idx.snd)
  have vv : ∀ i, M.mem (v i) R := Fin.cases cr (Fin.cases xr (Fin.cases fr (Fin.cases gr (fun j=>j.elim0))))
  have rf u (ur : M.mem u R) := fn0_of_function_l K ((real.2 u).mp ur)
  have vrd {r₀ z₀ ar₀ az₀ b₀ d₀ m₀} (h1 : M.mem r₀ R) (h2 : M.mem z₀ R)
      (h3 : M.mem ar₀ R) (h4 : M.mem az₀ R) (h5 : M.mem b₀ R) (h6 : M.mem d₀ R) (h7 : M.mem m₀ R) :=
    evalBody_read Z real idx raw data md (σ r₀ z₀ ar₀ az₀ b₀ d₀ m₀)
      (Fin.cases h7 (Fin.cases h6 (Fin.cases h5 (Fin.cases h4 (Fin.cases h3 (Fin.cases h2 (Fin.cases h1 vv))))))) rfl rfl
  constructor
  · rintro ⟨r₀,h1,z₀,h2,ar₀,h3,az₀,h4,b₀,h5,d₀,h6,m₀,h7,test⟩
    obtain ⟨cp,za,ra,bd,eq,yes⟩ := (vrd h1 h2 h3 h4 h5 h6 h7).mp test
    change m₀=label at eq
    subst m₀
    obtain ⟨rfl,rfl⟩ := gh_codePair_inj Z idx (rf r₀ h1) (rf z₀ h2) (rf r rr) (rf z zr) cp p₀
    obtain ⟨rfl,rfl⟩ := gh_codePair_inj Z idx (rf b₀ h5) (rf d₀ h6) (rf b br) (rf d dr) bd p₃
    obtain rfl := gh_pair_unique Z idx (rf _ h2) idx.fst za p₁
    obtain rfl := gh_pair_unique Z idx (rf _ h1) idx.fst ra p₂
    exact yes
  · intro yes
    have nar := (real.2 ar).mpr (fn0_function_l K p₂.1)
    have naz := (real.2 az).mpr (fn0_function_l K p₁.1)
    have mr := (real.2 label).mpr (fn0_function_l K p₃.1)
    exact ⟨r,rr,z,zr,ar,nar,az,naz,b,br,d,dr,label,mr,
      (vrd rr zr nar naz br dr mr).mpr ⟨p₀,p₁,p₂,p₃,rfl,yes⟩⟩

#print axioms gh_norm_external_eval_on_pair
end UltimateL.Intro.RankMarker